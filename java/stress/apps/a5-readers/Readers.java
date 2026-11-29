import bergdb.core.Db;
import bergdb.core.DbBuilder;
import bergdb.core.TestNodeSize;
import bergdb.dag.GetMany;
import bergdb.dag.Kvt;
import bergdb.stream.FileStream;

import java.io.File;
import java.util.*;
import java.util.concurrent.ConcurrentSkipListMap;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;
import java.util.concurrent.locks.ReentrantReadWriteLock;

/**
 * App 5 of 024-26: readers at older times while a writer deletes. One writer runs bulk
 * loads, scattered and ranged deletes, deletes of most keys and churn; R reader threads
 * read at times the writer has published (full scans, gets, range scans) and at the latest
 * state, and compare each result with the oracle's state at the read's actual lookup time.
 * With a retain duration, a read may be cut: then the first available lookup time must be
 * after the read's time.
 *
 * The oracle keeps the history of the last WINDOW transactions, up to PRUNE_EVERY more, and
 * the readers read at those transactions' times; older states are read at anchors, the
 * whole state at the time of one transaction in ANCHOR_EVERY (at most MAX_ANCHORS: when
 * full, every other one is dropped and the spacing doubles, so that they span the run). So
 * the oracle's heap is bounded by the window and the anchors, not by the run's length
 * (bergdb 028-91): until 2026-11-29 it kept every version since the start, about 13 kB a
 * transaction, and a run of 60 s at node size 30, alone on F53, filled a heap of 2 GB.
 *
 * Usage: java -cp bergdb-release.jar:out Readers SEED NODESIZE KEYS SECONDS READERS DIR [retainMs]
 */
public class Readers {
    static final int WINDOW = 5_000, PRUNE_EVERY = 5_000, ANCHOR_EVERY = 10_000, MAX_ANCHORS = 16;
    static final Common.Model m = new Common.Model();
    static final AtomicBoolean stop = new AtomicBoolean();
    static final AtomicReference<String> failure = new AtomicReference<>();
    static final AtomicLong reads = new AtomicLong(), cut = new AtomicLong(), scans = new AtomicLong(),
            anchorReads = new AtomicLong();
    /** The times of the window's transactions, oldest first; trimmed only under the write lock. */
    static final List<Long> published = Collections.synchronizedList(new ArrayList<>());
    /** Each an oracle of one state: a key's single version is its value at the anchor's time. */
    static final List<Common.Model> anchors = new CopyOnWriteArrayList<>();
    /** A reader holds the read lock from choosing its time to the end of its check; prune() the write lock. */
    static final ReentrantReadWriteLock lock = new ReentrantReadWriteLock();
    static volatile long prunedTo = Long.MIN_VALUE;    // the oracle has every state at this time and later
    static long txs, anchorEvery = ANCHOR_EVERY;        // the writer's
    static Db db;
    static long retain;

    public static void main(String[] a) throws Exception {
        long seed = Long.parseLong(a[0]);
        int nodeSize = Integer.parseInt(a[1]);
        int keys = Integer.parseInt(a[2]);
        int seconds = Integer.parseInt(a[3]);
        int readers = Integer.parseInt(a[4]);
        File dir = new File(a[5]);
        long retainMs = a.length > 6 ? Long.parseLong(a[6]) : 0;
        retain = retainMs * 10_000L;
        Common.rmrf(dir);
        DbBuilder b = TestNodeSize.builder(nodeSize).mainStream(new FileStream(dir, false));  // TestNodeSize: since 026-08 the size setters are package-private (028-23)
        if (seed % 2 == 0) b.cacheSizeIndicator(3_000_000);
        db = b.start();
        db.setStartupDistance(400_000);     // after the start since bergdb 028-13
        if (retain > 0) db.setRetainDuration(retain);
        long t0 = System.currentTimeMillis();
        Thread w = new Thread(() -> writer(seed, keys), "writer");
        List<Thread> rs = new ArrayList<>();
        for (int i = 0; i < readers; i++) {
            final long rseed = seed * 100 + i;
            rs.add(new Thread(() -> reader(rseed), "reader-" + i));
        }
        w.start();
        for (Thread t : rs) t.start();
        while (System.currentTimeMillis() - t0 < seconds * 1000L && failure.get() == null) Thread.sleep(200);
        stop.set(true);
        w.join();
        for (Thread t : rs) t.join();
        db.close();
        if (failure.get() != null) {
            System.out.println("FAIL Readers seed " + seed + " node " + nodeSize + ": " + failure.get());
            System.exit(1);
        }
        Common.log("OK Readers seed " + seed + " node " + nodeSize + " readers " + readers + " retain " + retainMs + ": "
                + txs + " transactions, " + reads.get() + " checked reads (" + scans.get() + " full scans, "
                + anchorReads.get() + " at " + anchors.size() + " anchors), " + cut.get() + " cut reads, "
                + (System.currentTimeMillis() - t0) + " ms");
    }

    static void fail(String s) { failure.compareAndSet(null, s); stop.set(true); }

    static void writer(long seed, int nKeys) {
        Random r = new Random(seed);
        int counter = 0;
        try {
            while (!stop.get()) {
                // load
                List<Common.K> ks = new ArrayList<>();
                while (m.latest.size() + ks.size() < nKeys) {
                    int c = counter++;
                    byte[] k = r.nextBoolean() ? new byte[] {0x10, (byte) (c >>> 16), (byte) (c >>> 8), (byte) c}
                            : new byte[] {0x20, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, (byte) (c >>> 16), (byte) (c >>> 8), (byte) c};
                    ks.add(new Common.K(k));
                }
                Collections.shuffle(ks, r);
                batches(r, ks, false);
                // scattered deletes of half
                ks = new ArrayList<>();
                for (Common.K k : m.latest.keySet()) if (r.nextBoolean()) ks.add(k);
                Collections.shuffle(ks, r);
                batches(r, ks, true);
                // ranged deletes
                List<Common.K> live = new ArrayList<>(m.latest.keySet());
                if (live.size() > 10) {
                    int from = r.nextInt(live.size());
                    batches(r, new ArrayList<>(live.subList(from, Math.min(live.size(), from + live.size() / 3))), true);
                }
                // churn
                for (int i = 0; i < 100 && !stop.get(); i++) {
                    live = new ArrayList<>(m.latest.keySet());
                    if (live.isEmpty()) break;
                    Map<Common.K, byte[]> ops = new LinkedHashMap<>();
                    int from = r.nextInt(live.size());
                    for (int j = 0; j < 1 + r.nextInt(40); j++) {
                        Common.K k = live.get((from + r.nextInt(100)) % live.size());
                        ops.put(k, r.nextInt(3) == 0 ? Common.DELETED : Common.value(r, 50));
                    }
                    run(ops);
                }
                // delete most
                ks = new ArrayList<>();
                int i = 0;
                for (Common.K k : m.latest.keySet()) if (i++ % 25 != 0) ks.add(k);
                batches(r, ks, true);
            }
        } catch (Throwable t) {
            fail("writer: " + t);
            t.printStackTrace(System.out);
        }
    }

    static void batches(Random r, List<Common.K> ks, boolean delete) {
        int i = 0;
        while (i < ks.size() && !stop.get()) {
            int n = 1 + r.nextInt(Db.MAX_OPERATIONS);
            Map<Common.K, byte[]> ops = new LinkedHashMap<>();
            for (int j = i; j < Math.min(ks.size(), i + n); j++) ops.put(ks.get(j), delete ? Common.DELETED : Common.value(r, 60));
            run(ops);
            i += n;
        }
    }

    static void run(Map<Common.K, byte[]> ops) {
        long tt = Common.exec(db, m, ops);
        published.add(tt);
        txs++;
        if (txs % anchorEvery == 0) anchor(tt);
        if (txs % PRUNE_EVERY == 0) prune();
    }

    /** Keeps the whole state at tt, the last transaction's time, as an anchor. */
    static void anchor(long tt) {
        Common.Model a = new Common.Model();
        for (Map.Entry<Common.K, byte[]> e : m.latest.entrySet()) {
            ConcurrentSkipListMap<Long, byte[]> h = new ConcurrentSkipListMap<>();
            h.put(m.writeTimeAt(e.getKey(), tt), e.getValue());
            a.hist.put(e.getKey(), h);
        }
        a.lastTime = tt;
        anchors.add(a);
        if (anchors.size() > MAX_ANCHORS) {        // keeps the first and every other one
            int[] i = {0};
            anchors.removeIf(x -> i[0]++ % 2 == 1);
            anchorEvery *= 2;
        }
    }

    /** Forgets the oracle's history before the window's first time, while no reader checks. */
    static void prune() {
        lock.writeLock().lock();
        try {
            int n = published.size();
            if (n <= WINDOW) return;
            published.subList(0, n - WINDOW).clear();
            long t = published.get(0) - 1;
            m.prune(t);
            prunedTo = t;
        } finally {
            lock.writeLock().unlock();
        }
    }

    static void reader(long seed) {
        Random r = new Random(seed);
        try {
            while (!stop.get()) {
                if (published.isEmpty()) { Thread.sleep(5); continue; }
                int kind = r.nextInt(10);
                int what = r.nextInt(4);
                if (what == 3) {
                    latest(r);
                    reads.incrementAndGet();
                    continue;
                }
                lock.readLock().lock();
                try {
                    check(r, kind, what);
                } finally {
                    lock.readLock().unlock();
                }
            }
        } catch (Throwable t) {
            fail(Thread.currentThread().getName() + ": " + t);
            t.printStackTrace(System.out);
        }
    }

    /** One check at a time of the window or an anchor's; the caller holds the read lock. */
    static void check(Random r, int kind, int what) {
        long t;
        Common.Model o = m;
        int n = published.size();
        Common.Model[] as = anchors.toArray(new Common.Model[0]);
        if (kind < 3) t = published.get(n - 1);
        else if (kind < 7 || (kind < 8 && as.length == 0)) t = published.get(r.nextInt(n));
        else if (kind < 8) { o = as[r.nextInt(as.length)]; t = o.lastTime; }
        else t = published.get(r.nextInt(n)) - 1;
        if (t <= 0) return;
        String name = Thread.currentThread().getName() + (o == m ? "" : " anchor");
        try {
            if (what == 0) { Common.verifyFull(db, o, t, name + " scan at " + t); scans.incrementAndGet(); }
            else if (what == 1) Common.verifyGets(db, o, t, r, 50, name + " gets at " + t);
            else Common.verifyRange(db, o, t, r, name + " range at " + t);
            reads.incrementAndGet();
            if (o != m) anchorReads.incrementAndGet();
        } catch (Common.Fail f) {
            fail(f.getMessage());
        } catch (RuntimeException e) {
            if (!Common.isNotAvailable(e)) throw e;
            long fa = db.getFirstAvailableLookupTime();
            if (fa <= t) fail("read at " + t + " cut, but first available is " + fa + ": " + e);
            if (retain == 0) fail("read at " + t + " cut with no retain duration: " + e);
            cut.incrementAndGet();
        }
    }

    /** A scan of the latest state: compared once the model has the transactions up to its time. */
    static void latest(Random r) throws InterruptedException {
        GetMany g = db.newGetMany();
        db.getMany(g);
        long actual = g.actualLookupTime;
        long until = System.currentTimeMillis() + 2000;
        while (m.lastTime < actual && System.currentTimeMillis() < until) Thread.sleep(1);
        if (m.lastTime < actual) return;      // a transaction of BergDB's own is the last
        List<Kvt> got = new ArrayList<>();
        for (Kvt kvt : g.result) if (!Common.isBergKey(bergdb.dag.Keys.toBytes(kvt.key))) got.add(kvt);
        lock.readLock().lock();       // not over the wait above, which waits for the writer
        try {
            if (actual < prunedTo) return;    // the oracle forgot that state meanwhile
            Common.compareScan(Thread.currentThread().getName() + " latest at " + actual, got, m, actual, true);
        } finally {
            lock.readLock().unlock();
        }
        scans.incrementAndGet();
    }
}
