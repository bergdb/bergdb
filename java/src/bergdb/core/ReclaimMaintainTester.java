package bergdb.core;

import java.io.IOException;
import java.util.concurrent.atomic.AtomicReference;

import bergdb.common.StringUtil;
import bergdb.dag.Keys;
import bergdb.nanotest.Assert;
import bergdb.nanotest.Nano;
import bergdb.pub.util.Clock;
import bergdb.pub.util.IllegalDbStateException;
import bergdb.storage.RecoverableStream;
import bergdb.stream.CutStream;

/**
 * Tests of Db.maintain(budget) (bergdb 024-32, 031-04): a call's work is bounded by its
 * budget, a call when nothing is due writes nothing, an emptied database that is not
 * written to comes back to about a fresh one's stream by maintain() calls alone, also when
 * emptied again after a cut, one written slowly keeps little, and one with live values
 * that is not written to is quiet (028-51), reads are right during and after, and the
 * stream follows the calls, also over a restart (010-01, P2). A pass begins once the take
 * before it has reached the last record (028-89), also over restarts.
 */
public class ReclaimMaintainTester {
    private static final long SEC = Clock.UNITS_PER_SEC;
    private static final long MS = SEC / 1000;
    private static final byte[] HELLO = StringUtil.toBytes("Hello world!");
    
    /** The budget of a call in these tests: the least, about 100 kB written. */
    private static final int BUDGET = Reclaim.MAINTAIN_MIN_BUDGET;
    
    /**
     * What an emptied database may keep beyond twice a fresh one's stream: 600 kB, as
     * 024-32's G5 allows (java/stress/CountGates.java).
     */
    private static final long ALLOWANCE = 3L * RecoverableStream.META_BLOCK_DISTANCE;
    
    /**
     * testPassAfterTheTake's bound of the stream kept after the deletes: 401,968 bytes
     * measured, 1.59 times the live bytes, and 1,413,344 bytes, 5.58 times, before 028-89
     * (2026-11-30, on 028-65's census).
     */
    private static final long KEPT_BOUND = 600000;

    private ReclaimMaintainTester() {}

    /** A database on a CutStream (reads below the cut are refused) and a test clock. */
    private static final class Run {
        CutStream stream = new CutStream();
        final CoreTestClock clock = new CoreTestClock();
        final int startupDistance;
        final boolean smallNodes;   // Node size 8 (DbBuilder.maxNodeSize8), else the default.
        final long takeBytes;       // DbBuilder.testMaintainTakeBytes (bergdb 028-89)
        long time = SEC;
        Db db;
        Reclaim.Stats stats;
        long liveTime;      // The time of the live keys' put, after it "/a.txt" and they hold.

        Run(long retain) {
            this(retain, 100000);
        }

        Run(long retain, int startupDistance) {
            this(retain, startupDistance, false);
        }

        Run(long retain, int startupDistance, boolean smallNodes) {
            this(retain, startupDistance, smallNodes, Reclaim.MAINTAIN_TAKE_BYTES);
        }

        Run(long retain, int startupDistance, boolean smallNodes, long takeBytes) {
            this.startupDistance = startupDistance;
            this.smallNodes = smallNodes;
            this.takeBytes = takeBytes;
            clock.setTime(time);
            start();
            if (retain != Long.MAX_VALUE) {
                db.setRetainDuration(retain);
            }
            exec(db.trans().put("/a.txt", HELLO));
        }

        void start() {
            final DbBuilder builder = Db.builder().testSetup(stream).clock(clock)
                    .testMaintainTakeBytes(takeBytes);
            if (smallNodes) {
                builder.maxNodeSize8();
            }
            db = builder.start();
            db.setStartupDistance(startupDistance);
            synchronized (db.internal().getWriteLock()) {
                stats = db.internal().reclaim().enableStats();
            }
        }

        void tick() {
            advance(MS);
        }

        void advance(long dt) {
            time += dt;
            clock.setTime(time);
        }

        /** Calls maintain() with the largest budget. */
        void maintainUntilFalse() {
            db.maintain(Reclaim.MAINTAIN_MAX_BUDGET);
        }
        
        /** Calls maintain(BUDGET); returns whether it wrote. */
        boolean maintain() {
            final long length = db.getStreamLength();
            db.maintain(BUDGET);
            return db.getStreamLength() != length;
        }

        void exec(Trans.Builder b) {
            tick();
            db.execute(b.build());
        }

        /** Puts n keys "/k/i" of 100 bytes, 100 a transaction, and 'live' keys "/live/i". */
        void fill(int n, int live) {
            for (int i = 0; i < n; i += 100) {
                Trans.Builder b = db.trans();
                for (int j = i; j < i + 100 && j < n; j++) b.put("/k/" + j, new byte[100]);
                exec(b);
            }
            Trans.Builder b = db.trans();
            for (int j = 0; j < live; j++) b.put("/live/" + j, "v" + j);
            exec(b);
            liveTime = db.currentTime();
        }

        void deleteAll(int n) {
            for (int i = 0; i < n; i += 100) {
                Trans.Builder b = db.trans();
                for (int j = i; j < i + 100 && j < n; j++) b.delete("/k/" + j);
                exec(b);
            }
        }

        /**
         * Puts n keys "/c/(j mod 97)/j" of 20 random bytes, 100 a transaction (028-65's
         * LiveProbe).
         */
        void fillSmall(int n) {
            final java.util.Random random = new java.util.Random(1);
            for (int i = 0; i < n; i += 100) {
                Trans.Builder b = db.trans();
                for (int j = i; j < i + 100 && j < n; j++) {
                    final byte[] v = new byte[20];
                    random.nextBytes(v);
                    b.put("/c/" + (j % 97) + "/" + j, v);
                }
                exec(b);
            }
        }

        /** Deletes the first n keys of fillSmall(), 100 a transaction. */
        void deleteSmall(int n) {
            for (int i = 0; i < n; i += 100) {
                Trans.Builder b = db.trans();
                for (int j = i; j < i + 100 && j < n; j++) b.delete("/c/" + (j % 97) + "/" + j);
                exec(b);
            }
        }

        /**
         * Calls maintain(1000) a second apart until five in a row write nothing (028-65's
         * LiveProbe); at most 10,000 calls, a hang guard.
         */
        void rest() {
            int quiet = 0;
            for (int i = 0; quiet < 5; i++) {
                Assert.assertTrue("at rest within 10,000 calls", i < 10000);
                advance(SEC);
                final long length = db.getStreamLength();
                db.maintain(1000);
                quiet = db.getStreamLength() == length ? quiet + 1 : 0;
            }
        }

        long records() {
            return stats.user.records + stats.step.records + stats.table.records;
        }

        long kept() {
            return db.getStreamLength() - db.getFirstAvailablePos();
        }

        byte[] get(long time, String key) {
            return db.getOne(time, Keys.toSegments(key), db.newGetData());
        }

        void restart() {
            db.close();
            stream = stream.copy();
            start();
        }

        /** The stream's bytes from its first position to its end. */
        byte[] bytes() throws IOException {
            return bytes(0);
        }

        /** The stream's bytes from 'from', or its first position if later, to its end. */
        byte[] bytes(long from) throws IOException {
            long first = Math.max(from, stream.getFirstPos());
            byte[] b = new byte[(int) (stream.getLength() - first)];
            stream.read(first, b, 0, b.length);
            return b;
        }
    }

    /**
     * With the retain duration forever nothing is due; on a fresh database with a finite one,
     * one pass and its cut, then nothing (bergdb 031-04).
     */
    @Nano
    public static void testNothingDue() {
        for (long retain : new long[] {Long.MAX_VALUE, SEC}) {
            Run r = new Run(retain);
            try {
                r.fill(1000, 0);
                long length = r.db.getStreamLength();
                for (int i = 0; i < 3000; i++) {
                    r.tick();
                    final boolean wrote = r.maintain();
                    Assert.assertFalse("retain " + retain + ", call " + i,
                            wrote && (retain == Long.MAX_VALUE || i >= 1500));
                    if (i == 1500) {
                        length = r.db.getStreamLength();
                    }
                }
                Assert.assertEquals("nothing written, retain " + retain, length,
                        r.db.getStreamLength());
            } finally {
                r.db.close();
            }
        }
    }

    /** maintain() on a stopped database throws as a transaction does. */
    @Nano
    public static void testStopped() {
        Run r = new Run(SEC);
        r.db.close();
        try {
            r.db.maintain(BUDGET);
            throw new AssertionError("maintain() after close()");
        } catch (IllegalDbStateException e) {
            // expected
        }
    }

    /**
     * An emptied database, not written to after its deletes, comes back to about a fresh
     * hello-world database's stream by maintain() calls alone, one a millisecond of the
     * test clock (023-03, T1's second drive): each call's work is bounded by its budget, the
     * calls write nothing once it has converged, and reads are right throughout, also in a
     * thread of their own.
     */
    @Nano
    public static void testEmptiedDatabaseConverges() throws Exception {
        final int n = 20000, live = 50;
        Run twin = new Run(SEC);
        Run r = new Run(SEC);
        try {
            r.fill(n, live);
            r.deleteAll(n);
            twin.fill(0, live);
            final long keptBefore = r.kept();

            final AtomicReference<Throwable> failure = new AtomicReference<Throwable>();
            final Db db = r.db;
            final boolean[] stop = new boolean[1];
            Thread reader = new Thread(() -> {
                try {
                    for (int k = 0; !stopped(stop); k++) {
                        String key = "/live/" + (k % live);
                        byte[] v = db.getOne(Long.MAX_VALUE, Keys.toSegments(key),
                                db.newGetData());
                        Assert.assertEquals(key, "v" + (k % live), StringUtil.toString(v));
                    }
                } catch (Throwable e) {
                    failure.set(e);
                }
            });
            reader.start();

            long maxGrowth = 0, maxRecords = 0, lastTrue = -1, lengthAtLastTrue = -1;
            final int calls = 20000;      // 20 R
            for (int i = 0; i < calls; i++) {
                r.tick();
                twin.tick();
                final long length = r.db.getStreamLength(), records = r.records();
                r.db.maintain(BUDGET);
                twin.db.maintain(BUDGET);
                maxGrowth = Math.max(maxGrowth, r.db.getStreamLength() - length);
                maxRecords = Math.max(maxRecords, r.records() - records);
                if (r.db.getStreamLength() != length) {
                    lastTrue = i;
                    lengthAtLastTrue = r.db.getStreamLength();
                }
                if (i % 97 == 0) {
                    checkReads(r, live, n);
                }
            }
            synchronized (stop) {
                stop[0] = true;
            }
            reader.join(60_000);
            Assert.assertFalse("the reader thread did not end within 60 s", reader.isAlive());
            if (failure.get() != null) throw new AssertionError("the reader", failure.get());
            checkReads(r, live, n);

            // Bounded work: a call writes about its budget, and at most one part more: a
            // filler, a take, a step.
            Assert.assertTrue("growth of a call " + maxGrowth, maxGrowth
                    < BUDGET * Reclaim.MAINTAIN_UNIT + RecoverableStream.META_BLOCK_DISTANCE
                    + Reclaim.MAINTAIN_TAKE_BYTES + 100000);
            Assert.assertTrue("records of a call " + maxRecords, maxRecords <= 100);
            // Converged, and quiet: the last 5 R wrote nothing.
            Assert.assertTrue("last call with work " + lastTrue, lastTrue < calls - 5000);
            Assert.assertEquals(lengthAtLastTrue, r.db.getStreamLength());
            Assert.assertFalse(r.maintain());
            // About a fresh database's stream: within twice the twin's and 600 kB.
            final long allowance = ALLOWANCE;
            Assert.assertTrue("kept " + r.kept() + " (before " + keptBefore + "), the twin's "
                    + twin.kept(), r.kept() <= 2 * twin.kept() + allowance);
            Assert.assertTrue("kept before " + keptBefore, keptBefore > 4 * allowance);

            // And after a restart.
            r.restart();
            checkReads(r, live, n);
            Assert.assertFalse(r.maintain());
        } finally {
            r.db.close();
            twin.db.close();
        }
    }

    /**
     * An emptied database that maintain() has brought back, then filled and emptied again,
     * is brought back again by maintain() calls alone (bergdb 028-51). Its first cut is that
     * of the first iteration, which cuts at its own pStart: until 028-51, M1 began an
     * iteration only if its own cut released 400 kB, and with a startup distance above half
     * the second filling's stream, so that no commit began one, that stream stayed for good.
     * Since 031-04 every pass that a call begins cuts at its own pStart.
     */
    @Nano
    public static void testEmptiedAgainAfterACut() {
        final int n = 20000, sd = 5000000;
        Run twin = new Run(SEC, sd);
        Run r = new Run(SEC, sd);
        try {
            for (Run x : new Run[] {r, twin}) {
                x.fill(4000, 0);
                x.deleteAll(4000);
                for (int i = 0; i < 3000 && x.db.getFirstAvailablePos() == 0; i++) {
                    x.tick();
                    x.maintainUntilFalse();
                }
                Assert.assertTrue("the first cut", x.db.getFirstAvailablePos() > 0);
            }
            r.fill(n, 0);
            r.deleteAll(n);
            final long keptBefore = r.kept();

            long lastWork = -1;
            final int calls = 10000;      // 10 R
            for (int i = 0; i < calls; i++) {
                r.tick();
                twin.tick();
                final long length = r.db.getStreamLength();
                r.db.maintain(BUDGET);
                twin.db.maintain(BUDGET);
                if (r.db.getStreamLength() != length) {
                    lastWork = i;
                }
            }
            final long allowance = ALLOWANCE;
            Assert.assertTrue("kept before " + keptBefore, keptBefore > 4 * allowance);
            Assert.assertTrue("kept " + r.kept() + " (before " + keptBefore + "), the twin's "
                    + twin.kept(), r.kept() <= 2 * twin.kept() + allowance);
            Assert.assertTrue("last call with work " + lastWork, lastWork < calls - 3000);
            Assert.assertFalse(r.maintain());
        } finally {
            r.db.close();
            twin.db.close();
        }
    }

    /**
     * A database written slowly, with maintain() of the largest budget after each commit, keeps about
     * the stream of a few retain durations, not twice its startup distance (bergdb 028-51;
     * 028-47, finding F1): a value of 10 kB every 10 ms, 1 MB a retain duration R, so that
     * R/4 writes less than the 400 kB that M1 asks a cut to release, and a startup distance
     * of 5 MB, so that no commit begins an iteration before 10 MB of growth. Until 028-51,
     * once the first iteration (or one that began R/4 after an iteration with nothing to
     * cut) was cut, M1 began no iteration, and the stream kept grew to about 10 MB.
     */
    @Nano
    public static void testSlowlyWritten() {
        final int sd = 5000000, perR = 100, rs = 30;
        Run r = new Run(SEC, sd);
        try {
            final byte[] v = new byte[10000];
            long maxKept = 0;
            for (int i = 1; i <= rs * perR; i++) {
                v[0] = (byte) i;
                v[1] = (byte) (i >> 8);
                r.advance(SEC / perR - MS);
                r.exec(r.db.trans().put("/w", v));
                r.maintainUntilFalse();
                if (r.db.getFirstAvailablePos() > 0) {
                    maxKept = Math.max(maxKept, r.kept());
                }
            }
            Assert.assertTrue("a cut", r.db.getFirstAvailablePos() > 0);
            // At most the writes of 4 R and the allowance of testEmptiedDatabaseConverges:
            // 3.5 MB measured (028-51), 12.1 MB before 028-51.
            Assert.assertTrue("kept " + maxKept, maxKept < 4 * perR * v.length + ALLOWANCE);
        } finally {
            r.db.close();
        }
    }

    /**
     * A database with live values, not written to, is quiet after the first iteration's
     * cut (bergdb 028-51): the stream since that iteration began holds its rewrites of every
     * live value, and a rule that counted it would begin iterations that rewrite them
     * again and again, about an R apart, to release only their own copies. Since 031-04 a
     * call begins a pass only while the stream kept holds a record of the application's.
     */
    @Nano
    public static void testLiveDatabaseQuiet() {
        Run r = new Run(SEC, 5000000);
        try {
            r.fill(5000, 0);                // 5,000 live values, about 700 kB of stream
            final int calls = 10000;        // 10 R
            long lengthAtHalf = -1;
            for (int i = 0; i < calls; i++) {
                r.tick();
                r.maintainUntilFalse();
                if (i == calls / 2) {
                    lengthAtHalf = r.db.getStreamLength();
                }
            }
            Assert.assertTrue("the first cut", r.db.getFirstAvailablePos() > 0);
            Assert.assertEquals("written in the last 5 R", lengthAtHalf,
                    r.db.getStreamLength());
            Assert.assertFalse(r.maintain());
        } finally {
            r.db.close();
        }
    }

    /**
     * The handover of the write lock (bergdb 031-04, Q9): a commit that waits for the lock
     * goes before the next part of maintain() calls that wait with it, here two calls at
     * once. The test holds the lock, starts the commit, waits until it counts as waiting
     * (writersWaiting), starts the calls, waits until both have begun to give way
     * (Db.TestHooks.givingWay, in the handover's wait, which ends only when the commit has
     * the lock), and lets the lock go: the first record after that is the commit's, and the
     * calls then write their parts. writersWaiting is 0 at the end. Since bergdb 031-06 the
     * test waits for the hook, not for the threads' state, TIMED_WAITING, which it sampled:
     * a thread that parks for 20 us and then waits for a core is RUNNABLE most of the time
     * on a loaded machine, and the sample failed once so (031-06's landing, step 1). The
     * waits' time limits are hang guards.
     */
    @Nano
    public static void testCommitGoesBeforeTheNextPart() throws Exception {
        Run r = new Run(SEC);
        try {
            r.fill(5000, 0);
            r.advance(2 * SEC);         // past R: a call begins a pass, and writes
            final Db db = r.db;
            final AtomicReference<Throwable> failure = new AtomicReference<Throwable>();
            final Thread w = new Thread(() -> {
                try {
                    db.execute(db.trans().put("/w", "w").build());
                } catch (Throwable e) {
                    failure.set(e);
                }
            });
            final Thread[] m = new Thread[2];
            for (int i = 0; i < m.length; i++) {
                m[i] = new Thread(() -> {
                    try {
                        db.maintain(Reclaim.MAINTAIN_MAX_BUDGET);
                    } catch (Throwable e) {
                        failure.set(e);
                    }
                });
            }
            final java.util.concurrent.CountDownLatch givingWay =
                    new java.util.concurrent.CountDownLatch(m.length);
            final long released;
            synchronized (db.internal().getWriteLock()) {
                w.start();
                final long end = System.nanoTime() + 60_000_000_000L;
                while (db.internal().writersWaiting() == 0 && System.nanoTime() < end) {
                    Thread.sleep(1);
                }
                Assert.assertEquals("the commit waits", 1, db.internal().writersWaiting());
                Db.testHooks = new Db.TestHooks() {
                    public void givingWay() {
                        givingWay.countDown();
                    }
                    public void transExecuted(Db.ExecuteData x) {}
                    public void valueNodeCreated(bergdb.dag.ValueNode node, long[] key) {}
                    public void nodeTouched(bergdb.dag.Node node) {}
                    public void nodeReplaced(bergdb.dag.Node node) {}
                };
                for (Thread t : m) t.start();
                Assert.assertTrue("the calls give way", givingWay.await(60,
                        java.util.concurrent.TimeUnit.SECONDS));
                Assert.assertEquals("the commit still waits", 1, db.internal().writersWaiting());
                released = db.getStreamLength();
            }
            w.join(60_000);
            for (Thread t : m) t.join(60_000);
            Db.testHooks = null;
            if (failure.get() != null) throw new AssertionError("failed", failure.get());
            Assert.assertFalse("the threads ended", w.isAlive() || m[0].isAlive()
                    || m[1].isAlive());
            Assert.assertTrue("the calls wrote", db.getStreamLength() > released);
            Assert.assertEquals("no writer waits", 0, db.internal().writersWaiting());
            synchronized (db.internal().getWriteLock()) {
                NodeStream.TransIterator ti =
                        db.internal().nodeStream().createTransIteratorFromExactStartupPos(released);
                Assert.assertTrue(ti.next());
                Assert.assertTrue("the first record is the commit's",
                        r.get(ti.transTime, "/w") != null);
                Assert.assertNull(r.get(ti.transTime - 1, "/w"));
            }
        } finally {
            Db.testHooks = null;
            r.db.close();
        }
    }

    /**
     * A call of maintain() whose thread's interrupt flag is set waits for a commit that
     * waits for the write lock as any call does, in parks of 20 us, and ends with the flag
     * set (bergdb 028-83; 031-08, UA-9). The Pub API's guide, "Interrupts": maintain()
     * ignores an interrupt until it is done, and the flag is set when the call returns or
     * throws. Until 028-83 the handover's parks (Db.giveWayToWriters) returned at once
     * while the flag was set, and the call spun on a core as long as commits came:
     * MaintainSpins of 031-08 measured 3,961 ms of CPU in 5 s beside 8 writers. The test
     * holds the lock with a commit that waits for it, starts the call with the flag set,
     * waits until the call gives way (Db.TestHooks.givingWay), holds the lock 200 ms more,
     * and lets it go; the hook gaveWay gives the parks of the wait, which the hooks time. A
     * park waits 20 us or more unless the flag is set or it is woken, so the parks are at
     * most the wait's time over 20 us; the bound is twice that, and 1,000 more. The
     * spinning wait made one turn every few hundred nanoseconds, a hundred times more. The
     * count does not depend on the machine's speed: a slow or loaded machine parks longer
     * and counts fewer; the 200 ms is not a limit, and the waits' time limits are hang
     * guards. The call may then throw for its sync, as maintain()'s Javadoc allows for an
     * interrupt: a StreamIoException whose cause is an InterruptedIOException.
     */
    @Nano
    public static void testInterruptedCallWaits() throws Exception {
        Run r = new Run(SEC);
        try {
            r.fill(5000, 0);
            r.advance(2 * SEC);
            final Db db = r.db;
            final AtomicReference<Throwable> failure = new AtomicReference<Throwable>();
            final boolean[] flagAfter = new boolean[1];
            final long[] wait = new long[3];        // the wait's begin and end, its parks
            final Thread w = new Thread(() -> {
                try {
                    db.execute(db.trans().put("/w", "w").build());
                } catch (Throwable e) {
                    failure.set(e);
                }
            });
            final Thread m = new Thread(() -> {
                Thread.currentThread().interrupt();
                try {
                    db.maintain(Reclaim.MAINTAIN_MAX_BUDGET);
                } catch (bergdb.storage.StreamIoException e) {
                    if (!(e.getCause() instanceof java.io.InterruptedIOException)) {
                        failure.set(e);
                    }
                } catch (Throwable e) {
                    failure.set(e);
                }
                flagAfter[0] = Thread.interrupted();
            });
            final java.util.concurrent.CountDownLatch givingWay =
                    new java.util.concurrent.CountDownLatch(1);
            final java.util.concurrent.CountDownLatch gaveWay =
                    new java.util.concurrent.CountDownLatch(1);
            synchronized (db.internal().getWriteLock()) {
                w.start();
                final long end = System.nanoTime() + 60_000_000_000L;
                while (db.internal().writersWaiting() == 0 && System.nanoTime() < end) {
                    Thread.sleep(1);
                }
                Assert.assertEquals("the commit waits", 1, db.internal().writersWaiting());
                Db.testHooks = new Db.TestHooks() {
                    public void givingWay() {
                        if (Thread.currentThread() == m && givingWay.getCount() > 0) {
                            wait[0] = System.nanoTime();
                            givingWay.countDown();
                        }
                    }
                    public void gaveWay(long parks) {
                        if (Thread.currentThread() == m && gaveWay.getCount() > 0) {
                            wait[1] = System.nanoTime();
                            wait[2] = parks;
                            gaveWay.countDown();
                        }
                    }
                    public void transExecuted(Db.ExecuteData x) {}
                    public void valueNodeCreated(bergdb.dag.ValueNode node, long[] key) {}
                    public void nodeTouched(bergdb.dag.Node node) {}
                    public void nodeReplaced(bergdb.dag.Node node) {}
                };
                m.start();
                Assert.assertTrue("the call gives way", givingWay.await(60,
                        java.util.concurrent.TimeUnit.SECONDS));
                Thread.sleep(200);
                Assert.assertEquals("the commit still waits", 1, db.internal().writersWaiting());
            }
            Assert.assertTrue("the wait ends", gaveWay.await(60,
                    java.util.concurrent.TimeUnit.SECONDS));
            w.join(60_000);
            m.join(60_000);
            Db.testHooks = null;
            if (failure.get() != null) throw new AssertionError("failed", failure.get());
            Assert.assertFalse("the threads ended", w.isAlive() || m.isAlive());
            Assert.assertTrue("the flag is set after the call", flagAfter[0]);
            final long waitNanos = wait[1] - wait[0];
            final long bound = 1000 + 2 * waitNanos / 20_000;
            Assert.assertTrue("the wait of " + waitNanos / 1000 + " us made " + wait[2]
                    + " parks, more than " + bound + ": it spun", wait[2] <= bound);
            Assert.assertEquals("no writer waits", 0, db.internal().writersWaiting());
        } finally {
            Db.testHooks = null;
            r.db.close();
        }
    }

    private static boolean stopped(boolean[] stop) {
        synchronized (stop) {
            return stop[0];
        }
    }

    /** The live keys and "/a.txt" at the latest time and at the first available time. */
    private static void checkReads(Run r, int live, int n) {
        final long first = Math.max(r.liveTime, r.db.getFirstAvailableLookupTime());
        for (long t : new long[] {Long.MAX_VALUE, first}) {
            Assert.assertEquals("Hello world!", StringUtil.toString(r.get(t, "/a.txt")));
            for (int j = 0; j < live; j += 7) {
                Assert.assertEquals("v" + j, StringUtil.toString(r.get(t, "/live/" + j)));
            }
        }
        Assert.assertNull(r.get(Long.MAX_VALUE, "/k/" + (n / 2)));
    }

    /**
     * The take before a pass (bergdb 028-89): a call begins a pass only once the take has
     * reached the stream's last record, so that the index nodes that the records before it
     * keep dirty, those of M4's own takes among them, are written before its pStart and its
     * cut drops them. 20,000 keys of 20 bytes at node size 8 and a startup distance of 50 MB,
     * then 90 % of them deleted: each pass begins with D holding the last record only, and
     * the calls keep less than KEPT_BOUND.
     */
    @Nano
    public static void testPassAfterTheTake() {
        Run r = new Run(SEC, 50000000, true);
        try {
            r.fillSmall(20000);
            r.rest();
            r.deleteSmall(18000);
            r.rest();
            final java.util.List<Integer> passD;
            synchronized (r.db.internal().getWriteLock()) {
                passD = new java.util.ArrayList<Integer>(r.stats.passD);
            }
            Assert.assertTrue("passes " + passD, passD.size() >= 2);
            for (int d : passD) {
                Assert.assertEquals("D at the begin of each pass, " + passD, 1, d);
            }
            Assert.assertTrue("kept " + r.kept(), r.kept() < KEPT_BOUND);
            Assert.assertFalse(r.maintain());
        } finally {
            r.db.close();
        }
    }

    /**
     * The take before a pass over restarts (bergdb 028-89): M1 reads D's last record, the
     * index nodes that its take wrote (TransSeq.TransInfo.takenNodes), which a start counts
     * in the record (DbStarter), and its got-dirty nodes. The same calls, with a restart after
     * every fifth call while the take before the pass runs, give the same D's last record
     * after each restart and the same stream, byte for byte: the bytes that each call
     * appends, compared before a later cut drops them (sameCall).
     */
    @Nano
    public static void testTakeBeforeAPassOverRestarts() throws IOException {
        Run a = new Run(SEC, 50000000, true), b = new Run(SEC, 50000000, true);
        try {
            for (Run r : new Run[] {a, b}) {
                r.fillSmall(10000);
                r.deleteSmall(9000);
            }
            sameCall("before the calls", a, b, 0);
            for (int i = 0; i < 3000; i++) {
                if (i < 300 && i % 5 == 4) {
                    b.restart();
                    Assert.assertEquals("D after the restart at call " + i, lastOfD(a.db),
                            lastOfD(b.db));
                }
                a.tick();
                b.tick();
                final long from = a.db.getStreamLength();
                a.db.maintain(BUDGET);
                b.db.maintain(BUDGET);
                sameCall("call " + i, a, b, from);
            }
            Assert.assertTrue("cut", a.db.getFirstAvailablePos() > 0);
            Assert.assertEquals(a.db.getFirstAvailablePos(), b.db.getFirstAvailablePos());
            sameCall("after the calls", a, b, 0);
        } finally {
            a.db.close();
            b.db.close();
        }
    }

    /**
     * M1's second condition (bergdb 028-89, Reclaim.passTaken): with a take of one byte
     * beyond the share (DbBuilder.testMaintainTakeBytes), each part of the take before the
     * pass takes the transactions up to the first one with index nodes, so D does not
     * shrink and the first condition, D the last record only, is not reached; the pass
     * begins when the last record's take wrote no more index nodes than that record left
     * dirty, with D of several records, and the calls come to rest. A call does one part
     * (Db.TestHooks.maintainMaxParts), and the second run restarts before every call until
     * the pass has begun, so also immediately before the part whose plan begins it: the
     * same stream, byte for byte, each call's bytes compared (sameCall). After the pass's
     * cut, every key of fillSmall() is read in both runs, at the latest time and at the first
     * available lookup time, and compared with the values put (sameValues), and again after
     * a restart of both, whose cold reads go to the cut stream (bergdb 028-98).
     */
    @Nano
    public static void testPassWhenTheTakeNoLongerGains() throws IOException {
        Db.testHooks = new Db.TestHooks() {
            public void transExecuted(Db.ExecuteData x) {}
            public void valueNodeCreated(bergdb.dag.ValueNode node, long[] key) {}
            public void nodeTouched(bergdb.dag.Node node) {}
            public void nodeReplaced(bergdb.dag.Node node) {}
            public int maintainMaxParts() {
                return 1;
            }
        };
        Run a = null, b = null;
        try {
            a = new Run(SEC, 50000000, true, 1);
            b = new Run(SEC, 50000000, true, 1);
            for (Run r : new Run[] {a, b}) {
                r.fillSmall(2000);
                r.deleteSmall(1800);
            }
            sameCall("before the calls", a, b, 0);
            int restarts = 0, quiet = 0, i = 0;
            for (; quiet < 5; i++) {
                Assert.assertTrue("at rest within 20,000 calls", i < 20000);
                final boolean before = passes(a).isEmpty();
                if (before) {
                    b.restart();
                    restarts++;
                    Assert.assertEquals("D after the restart at call " + i, lastOfD(a.db),
                            lastOfD(b.db));
                }
                // 1 ms apart until the pass, then R apart, so that no call waits for R.
                a.advance(before ? MS : SEC);
                b.advance(before ? MS : SEC);
                final long from = a.db.getStreamLength();
                a.db.maintain(BUDGET);
                b.db.maintain(BUDGET);
                sameCall("call " + i, a, b, from);
                quiet = a.db.getStreamLength() == from ? quiet + 1 : 0;
            }
            final java.util.List<Integer> passD = passes(a);
            Assert.assertEquals("passes " + passD, 1, passD.size());
            Assert.assertTrue("D at the pass's begin " + passD + ", restarts " + restarts,
                    passD.get(0) > 1 && restarts > 10);
            Assert.assertEquals("the pass in the second run", passD, passes(b));
            Assert.assertTrue("cut", a.db.getFirstAvailablePos() > 0);
            Assert.assertEquals(a.db.getFirstAvailablePos(), b.db.getFirstAvailablePos());
            sameCall("after the calls", a, b, 0);
            Assert.assertFalse(a.maintain());
            for (Run r : new Run[] {a, b}) {
                sameValues("after the cut", r, 2000, 1800);
                r.restart();
                sameValues("after the cut and a restart", r, 2000, 1800);
            }
        } finally {
            Db.testHooks = null;
            if (a != null) a.db.close();
            if (b != null) b.db.close();
        }
    }

    /**
     * The values of fillSmall(n) and deleteSmall(deleted) (bergdb 028-98): every key of
     * fillSmall() read at the latest time and at the first available lookup time, the first
     * 'deleted' absent, the others with the value put; and "/a.txt", Run's first put.
     */
    private static void sameValues(String what, Run r, int n, int deleted) {
        final java.util.Random random = new java.util.Random(1);
        final long first = r.db.getFirstAvailableLookupTime();
        for (int j = 0; j < n; j++) {
            final byte[] v = new byte[20];
            random.nextBytes(v);
            final String key = "/c/" + (j % 97) + "/" + j;
            final byte[] expected = j < deleted ? null : v;
            for (long t : new long[] {Long.MAX_VALUE, first}) {
                Assert.assertTrue(what + ": " + key + " at " + t,
                        java.util.Arrays.equals(expected, r.get(t, key)));
            }
        }
        Assert.assertTrue(what + ": /a.txt",
                java.util.Arrays.equals(HELLO, r.get(Long.MAX_VALUE, "/a.txt")));
    }

    /** D's transactions at the begin of each pass of the run's session (Reclaim.Stats). */
    private static java.util.List<Integer> passes(Run r) {
        synchronized (r.db.internal().getWriteLock()) {
            return new java.util.ArrayList<Integer>(r.stats.passD);
        }
    }

    /**
     * The same stream after a call (010-01, P2): the same length, and the same bytes from
     * 'from', the length before the call, read before a later cut can drop them, after a
     * sync of both, so that the storage holds every byte that the write buffer held.
     */
    private static void sameCall(String what, Run a, Run b, long from) throws IOException {
        Assert.assertEquals(what + ": the length", a.db.getStreamLength(),
                b.db.getStreamLength());
        a.db.sync(bergdb.pub.util.SyncLevel.ORDINARY);
        b.db.sync(bergdb.pub.util.SyncLevel.ORDINARY);
        Assert.assertEquals(what + ": the length in the storage", a.db.getStreamLength(),
                a.stream.getLength());
        Assert.assertTrue(what + ": the same bytes",
                java.util.Arrays.equals(a.bytes(from), b.bytes(from)));
    }

    /** D as M1 reads it: its transactions, and the last one's position and node counts. */
    private static String lastOfD(Db db) {
        synchronized (db.internal().getWriteLock()) {
            final TransSeq d = db.internal().transSeq();
            final TransSeq.TransInfo last = d.last();
            return d.getSize() + " transactions, the last " + (last == null ? "none" : "at "
                    + last.tpos + ", taken " + last.takenNodes + ", got dirty "
                    + last.gotDirtyNodes.size());
        }
    }

    /**
     * The stream follows the calls (010-01, P2): the same calls, with a restart among them,
     * give the same stream, byte for byte (the bytes that each call appends, sameCall; until
     * 028-89 the stream kept at the end only), and the same cut.
     */
    @Nano
    public static void testSameStreamOverARestart() throws IOException {
        final int n = 10000;
        Run a = new Run(SEC), b = new Run(SEC);
        try {
            for (Run r : new Run[] {a, b}) {
                r.fill(n, 10);
                r.deleteAll(n);
            }
            sameCall("before the calls", a, b, 0);
            for (int i = 0; i < 6000; i++) {
                if (i == 1500 || i == 3100) {
                    b.restart();
                }
                a.tick();
                b.tick();
                final long from = a.db.getStreamLength();
                a.db.maintain(BUDGET);
                b.db.maintain(BUDGET);
                sameCall("call " + i, a, b, from);
            }
            Assert.assertTrue("cut", a.db.getFirstAvailablePos() > 0);
            Assert.assertEquals(a.db.getFirstAvailablePos(), b.db.getFirstAvailablePos());
            sameCall("after the calls", a, b, 0);
        } finally {
            a.db.close();
            b.db.close();
        }
    }
}
