package bergdb.core;

import java.util.Random;
import bergdb.pub.util.Clock;
import bergdb.stream.CutStream;

/**
 * bergdb 028-92: the prototype's figure (Db.getStreamSpace(), branch 028-92) against the
 * exact live bytes of a walk (028-65's Census, compiled with this probe), after each phase:
 * a fill of KEYS values of random sizes 0 to 2 VALUEBYTES (100 a transaction, 10 ms apart),
 * calls of maintain(BUDGET) a second apart until five in a row write nothing ("rest"), one
 * put of a byte, overwrites of 10, 30 and 100 % of the keys with new random sizes, overwrites
 * of 30 % with larger values (2 to 4 VALUEBYTES), deletes of 90 %, restarts (at rest, and
 * after writes), overwrites without calls until the figure is exact again (a commit's
 * iteration's cut), deletes of all but 50. Retain duration 1 s, a CutStream, a test clock.
 * Eviction as the system property evict sets it (none, values) or, with CACHE > 0, a budget
 * of CACHE bytes. "est" counts the replaced or deleted values whose size the figure
 * estimated, "reads" those whose size field it read (-Dspace.read=true), "resident" those in
 * memory. Each report ends with the stream's length and a CRC-32 of the stream kept.
 * -Dspace.none=true runs on main's jar (no figure); -Dspace.rounds=N makes the writes without
 * calls N rounds, so that both jars get the same actions; -Dspace.cache=true prints the
 * cache's figures. Kind: functional (bytes only).
 *
 * args: keys valueBytes budget startupDistance cache
 */
public class SpaceProbe {
    static final long SEC = Clock.UNITS_PER_SEC;
    static long time = SEC;
    static Db db;
    static CutStream s;
    static CoreTestClock clock;
    static int budget, vb, keys;
    static long cache;
    static boolean[] gone;
    static final Random r = new Random(1);

    static void rest() {
        int quiet = 0;
        while (quiet < 5) {
            time += SEC;
            clock.setTime(time);
            final long before = db.getStreamLength();
            db.maintain(budget);
            quiet = db.getStreamLength() == before ? quiet + 1 : 0;
        }
    }

    static final boolean NONE = Boolean.getBoolean("space.none");

    /** A CRC-32 of the stream kept, from the first available position to the end. */
    static long crc() {
        db.sync(bergdb.pub.util.SyncLevel.ORDINARY);
        final long fp = db.getFirstAvailablePos(), len = db.getStreamLength();
        final java.util.zip.CRC32 c = new java.util.zip.CRC32();
        final byte[] b = new byte[1 << 16];
        try {
            for (long p = fp; p < len; p += b.length) {
                final int n = (int) Math.min(b.length, len - p);
                s.read(p, b, 0, n);
                c.update(b, 0, n);
            }
        } catch (java.io.IOException e) {
            throw new RuntimeException(e);
        }
        return c.getValue();
    }

    static void report(String what) {
        final Census c = Census.of(db);
        final long v = c.live();
        final String stream = String.format(" stream %d crc %08x", db.getStreamLength(), crc());
        if (NONE) {         // main's jar: the stream and the walk only (-Dspace.none=true)
            System.out.println(String.format("%-34s kept %10d exact live %10d", what,
                    db.getStreamLength() - db.getFirstAvailablePos(), v) + stream);
            return;
        }
        figure(what, c, v, stream);
        if (Boolean.getBoolean("space.cache")) System.out.println("    " + db.internal().cacheStats());
    }

    static void figure(String what, Census c, long v, String stream) {
        final StreamSpace f = db.getStreamSpace();
        final long err = f.live - v;
        System.out.println(String.format("%-34s kept %10d exact live %10d (values %10d, key nodes %9d)"
                + " figure %10d %-11s err %+9d (%+.2f %%) waste exact %10d figure %10d"
                + " est %d (%d B) reads %d resident %d",
                what, f.kept, v, c.liveValues, c.liveIndex, f.live,
                new String[] {"EXACT", "ESTIMATE", "LOWER_BOUND"}[f.exactness],
                err, 100.0 * err / Math.max(1, v), Math.max(0, f.kept - v), f.waste(),
                f.estimatedValues, f.estimatedBytes, f.reads, f.resident) + stream);
        if (f.exactness == StreamSpace.EXACT && err != 0) {
            System.out.println("    MISMATCH: EXACT but off by " + err + "; values "
                    + (f.liveValues - c.liveValues) + ", key nodes " + (f.liveKeyNodes - c.liveIndex));
        }
    }

    static void start() {
        DbBuilder builder = Db.builder().testSetup(s).clock(clock);
        if (cache > 0) builder.cacheSizeIndicator(cache);
        db = builder.start();
    }

    static void restart() {
        db.close();
        s = s.copy();
        start();
    }

    static int min = 0;

    static byte[] value() {
        final byte[] v = new byte[min + r.nextInt(2 * vb + 1)];
        r.nextBytes(v);
        return v;
    }

    static String key(int j) { return "/c/" + (j % 97) + "/" + j; }

    static void puts(int n, boolean all) {
        for (int i = 0; i < n; i += 100) {
            Trans.Builder b = db.trans();
            for (int j = i; j < i + 100 && j < n; j++) {
                final int x = all ? j : r.nextInt(keys);
                if (gone[x]) continue;
                b.put(key(x), value());
            }
            time += SEC / 100;
            clock.setTime(time);
            db.execute(b.build());
        }
    }

    static void deletes(int from, int to) {
        for (int i = from; i < to; i += 100) {
            Trans.Builder b = db.trans();
            for (int j = i; j < i + 100 && j < to; j++) {
                b.delete(key(j));
                gone[j] = true;
            }
            time += SEC / 100;
            clock.setTime(time);
            db.execute(b.build());
        }
    }

    public static void main(String[] a) {
        keys = Integer.parseInt(a[0]);
        vb = Integer.parseInt(a[1]);
        budget = Integer.parseInt(a[2]);
        final int sd = Integer.parseInt(a[3]);
        cache = Long.parseLong(a[4]);
        gone = new boolean[keys];
        System.out.println("SpaceProbe " + keys + " keys, values 0 to " + 2 * vb + " bytes, budget "
                + budget + ", sd " + sd + ", cache " + cache + ", evict "
                + System.getProperty("evict", "-") + ", space.read "
                + System.getProperty("space.read", "false"));
        s = new CutStream();
        clock = new CoreTestClock();
        clock.setTime(time);
        start();
        db.setStartupDistance(sd);
        db.setRetainDuration(SEC);
        puts(keys, true);
        report("filled");
        rest();
        report("filled, rest");
        time += SEC; clock.setTime(time);
        db.execute(db.trans().put("/one", new byte[] {1}).build());
        rest();
        report("one put, rest");
        for (double share : new double[] {0.1, 0.3, 1.0}) {
            puts((int) (share * keys), false);
            report("overwrites " + share);
            rest();
            report("overwrites " + share + ", rest");
        }
        min = 2 * vb;
        puts((int) (0.3 * keys), false);
        min = 0;
        report("overwrites 0.3, larger");
        rest();
        report("overwrites 0.3, larger, rest");
        deletes(0, keys * 9 / 10);
        report("deletes 90 %");
        rest();
        report("deletes 90 %, rest");
        restart();
        report("restart at rest");
        puts(keys / 10, false);
        report("restart, overwrites 0.1");
        restart();
        report("restart after writes");
        puts(keys / 10, false);
        report("overwrites 0.1");
        rest();
        report("overwrites 0.1, rest");
        restart();
        report("restart at rest");
        final long l0 = db.getStreamLength();
        int rounds = 0;
        // -Dspace.rounds=N: N rounds, for the same actions on main's jar (space.none).
        final int fixed = Integer.getInteger("space.rounds", -1);
        while (fixed >= 0 ? rounds < fixed
                : !NONE && db.getStreamSpace().exactness == StreamSpace.LOWER_BOUND && rounds < 50) {
            puts(keys / 10, false);
            rounds++;
        }
        report("overwrites without calls, " + rounds + " x 0.1");
        System.out.println("    the stream grew by " + (db.getStreamLength() - l0)
                + " bytes until the figure was not a lower bound");
        restart();
        report("restart");
        deletes(keys * 9 / 10, keys - 50);
        report("deletes all but 50");
        rest();
        report("deletes all but 50, rest");
        db.close();
    }
}
