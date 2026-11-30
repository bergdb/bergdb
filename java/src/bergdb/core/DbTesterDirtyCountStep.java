package bergdb.core;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.TreeMap;

import bergdb.dag.Dag;
import bergdb.dag.Keys;
import bergdb.dag.Node;
import bergdb.dag.ValueNode;
import bergdb.nanotest.Assert;
import bergdb.nanotest.Nano;
import bergdb.pub.util.Clock;
import bergdb.pub.util.DbException;
import bergdb.stream.CutStream;

/**
 * The count of a record's index nodes against the record's got-dirty set, for the records that
 * carry a reclaim step (bergdb 028-96; 030-41, part 2, K1-1). Since bergdb 031-06 a commit's
 * record can carry a step, whose touch makes dirty the index nodes on the paths of its copies
 * and its row before the batch (Db.touchPaths), and a touched node that the batch then
 * replaces stays in the record's got-dirty set (Db.endOfTrans), with the new nodes in its
 * place: a later record takes both. Such a node is not one that the writer PE writes, so the
 * proofs of the dirty-node bound (030-29, 030-36, 030-37: PE's writes), the tree checker's
 * C-T8 and DbTesterDirtyCount (the key nodes marked, less those replaced) do not count it.
 *
 * <p>For every record that carries a plan the test compares the record's own got-dirty key
 * nodes, all of them, with the count that Db.recordDirtyFits makes of the record: the walk,
 * Dag.dirtyNodeBound of the action's keys and then the plan's, and the cheap test where its
 * count is within the record's limit and the walk is not made. The test makes the two counts
 * itself, as recordDirtyFits does, in the hook kvApplied at the batch's last KV: after the
 * touch, which changes dirty marks only, and before the batch, so on the tree that the
 * admission walked, at the same lookup time. recordDirtyFits tells no hook, and the test adds
 * none. The got-dirty set is read in the hook beforeApply: the record's own nodes are the
 * set's nodes that the record's take did not write (the take's still-dirty nodes follow them
 * in the list; Db.handleStillDirtyNodes).</p>
 *
 * <p>Functional: no time is measured, and the clock is the test's. With the system property
 * dirtycountstep.print each run prints its figures and its largest records.</p>
 */
public class DbTesterDirtyCountStep {
    private static final long SEC = Clock.UNITS_PER_SEC;

    /** The most operations of an action of the test; L1 is 500 (bergdb 024-17). */
    private static final int MAX_OPS = 480;

    /** Touched nodes replaced in one record that count as many (Probe.largestReplaced). */
    private static final int MANY = 10;

    private DbTesterDirtyCountStep() {}

    /** A record's figures, for the largest ratio's line. */
    private static final class Rec {
        String what;
        long records;           // the number of the record among those with a plan
        int ops, copies;
        long keyNodes, touched, touchedReplaced, walk, cheap, maxNodes;

        public String toString() {
            return what + ", record " + records + ": " + ops + " operations of the action, "
                    + copies + " copies; " + keyNodes + " key nodes got dirty (" + touched
                    + " by the touch, " + touchedReplaced + " of them replaced by the batch), "
                    + "the walk's count " + walk + ", the cheap count " + cheap + ", the limit "
                    + maxNodes;
        }
    }

    /** The hooks: the counts of each record with a plan, and its got-dirty set. */
    private static final class Probe implements Db.TestHooks {
        final Db db;
        final int b;
        final Db.ExecuteData x;
        String what = "";               // the workload of the transaction being executed

        // Of the transaction being executed.
        final ArrayList<long[]> opKeys = new ArrayList<long[]>();
        final ArrayList<Boolean> opDeletes = new ArrayList<Boolean>();
        final Set<Node> touched = Collections.newSetFromMap(new IdentityHashMap<Node, Boolean>());
        final Set<Node> replaced = Collections.newSetFromMap(new IdentityHashMap<Node, Boolean>());
        long walk = -1, cheap = -1, maxNodes = -1;
        long joins0;

        // Of the run.
        long plans, steps, stepsOfParts, stepsWithReplaced, stepsWithJoins, stepsWithDeletes;
        long stepsCheapFits, stepsOverLimit, copies, touchedSum, touchedReplacedSum;
        long keyNodesSum, walkSum;      // of the records with a step
        long maxTops;
        Rec largest;                    // by keyNodes / walk, of the records with a step
        Rec largestReplaced;            // of those whose batch replaced MANY touched nodes
        Rec largestCheap;               // by keyNodes / cheap, where the cheap count fits
        Rec largestNoStep;              // of the records with a plan and no step
        long[][] lastCopies;            // the copies of the last record with a step
        String failure;                 // the first, with the record

        Probe(Db db, int b) {
            this.db = db;
            this.b = b;
            this.x = db.internal().x();
        }

        void fail(String s) {
            if (failure == null) failure = s;
        }

        public void kvApplied(long[] key, byte[] value) {
            opKeys.add(key);
            opDeletes.add(value == null);
            final Maintenance.Plan plan = x.plan;
            if (plan == null || opKeys.size() != x.trans.kvs.length + plan.kvs.length) {
                return;
            }
            // The batch's last KV: the counts of Db.recordDirtyFits, made as it makes them.
            final Set<long[]> planKeys =
                    Collections.newSetFromMap(new IdentityHashMap<long[], Boolean>());
            for (Kv kv : plan.kvs) planKeys.add(kv.getKey());
            final int n = opKeys.size();
            final long[][] keys = new long[n][];
            final boolean[] deletes = new boolean[n];
            final long height = 2 + 63 - Long.numberOfLeadingZeros(
                    Math.max(1, db.getStreamLength() / 48));
            long c = 0;
            int a = 0;
            for (int i = 0; i < n; i++) {
                final long[] k = opKeys.get(i);
                if (planKeys.contains(k)) continue;
                keys[a] = k;
                deletes[a] = opDeletes.get(i);
                c += (deletes[a] ? 20 : 3) * height * k.length + 3;
                a++;
            }
            if (a != x.trans.kvs.length) {
                fail(what + ": " + a + " KVs of the action in the batch, not "
                        + x.trans.kvs.length);
                return;
            }
            for (int i = 0; i < plan.kvs.length; i++) {
                keys[a + i] = plan.kvs[i].getKey();
                c += 3 * height * keys[a + i].length + 3;
            }
            cheap = c;
            maxNodes = (StoredTrans.dirtyLimit() - StoredTrans.TOP_BYTES)
                    / (32 + 16L * (b + 1) + 16);
            walk = db.internal().dag().dirtyNodeBound(db.lookupTime(Long.MAX_VALUE), keys,
                    deletes, db.newGetData());
        }

        public void nodeTouched(Node node) {
            // Before Db's listener: dirty here is dirty before the record.
            if (!node.isDirty()) touched.add(node);
        }

        public void nodeReplaced(Node node) {
            replaced.add(node);
        }

        public void beforePlan(Db.ExecuteData x) {
            joins0 = Dag.statJoins;
        }

        public void beforeApply(Db.ExecuteData x) {
            final Maintenance.Plan plan = x.plan;
            if (plan == null || plan.kvs.length == 0) {
                return;
            }
            plans++;
            final boolean step = plan.touchKeys != null;
            final Set<Node> taken = Collections.newSetFromMap(new IdentityHashMap<Node, Boolean>());
            for (Iterator<Node> it = x.transNodes.indexNodeIterator(); it.hasNext(); ) {
                taken.add(it.next());
            }
            final Rec rec = new Rec();
            long tops = 0;
            boolean tail = false;
            for (Node n : x.transInfo.gotDirtyNodes) {
                if (taken.contains(n)) {
                    tail = true;        // the take's still-dirty nodes, after the record's own
                    continue;
                }
                if (tail) fail(what + ": a node of the record's own after the take's");
                if (n.isTopNode()) {
                    tops++;
                } else {
                    rec.keyNodes++;
                }
                if (touched.contains(n)) {
                    if (!n.isTopNode()) rec.touched++;
                    if (!n.isTopNode() && replaced.contains(n)) rec.touchedReplaced++;
                    touched.remove(n);
                }
            }
            rec.what = what;
            rec.records = plans;
            rec.ops = x.trans.kvs.length;
            rec.copies = plan.copyKeys == null ? 0 : plan.copyKeys.length;
            rec.walk = walk;
            rec.cheap = cheap;
            rec.maxNodes = maxNodes;
            if (walk < 0) fail(rec + ": the record's count was not made");
            // Every node that the touch made dirty is in the set, replaced or not.
            if (!touched.isEmpty()) fail(rec + ": " + touched.size() + " nodes that the touch "
                    + "made dirty are not in the got-dirty set");
            if (!step && rec.touched > 0) fail(rec + ": a touch without a step");
            // The record's two top nodes at most (StoredTrans.TOP_BYTES): the one before it, if
            // its touch made it dirty, and its own.
            maxTops = Math.max(maxTops, tops);
            if (tops > 2) fail(rec + ": " + tops + " top nodes");

            // The claim: the key nodes of the record's got-dirty set are at most the walk's
            // count, and at most the cheap count where that is the one the admission used.
            if (rec.keyNodes > walk) {
                fail(rec + ": more key nodes than the walk's count");
            }
            if (cheap <= maxNodes && rec.keyNodes > cheap) {
                fail(rec + ": more key nodes than the cheap count, which fits the limit");
            }
            if (!step) {
                if (over(rec, 0, rec.walk, largestNoStep, 0, 1)) largestNoStep = rec;
                return;
            }
            steps++;
            if (x.trans.part) stepsOfParts++;
            if (rec.touchedReplaced > 0) stepsWithReplaced++;
            if (Dag.statJoins > joins0) stepsWithJoins++;
            boolean del = false;
            for (int i = 0; i < opDeletes.size(); i++) del |= opDeletes.get(i);
            if (del) stepsWithDeletes++;
            if (cheap <= maxNodes) stepsCheapFits++;
            if (walk > maxNodes) stepsOverLimit++;
            copies += rec.copies;
            touchedSum += rec.touched;
            touchedReplacedSum += rec.touchedReplaced;
            lastCopies = plan.copyKeys;
            if (largest == null || over(rec, 0, rec.walk, largest, 0, largest.walk)) {
                largest = rec;
            }
            if (rec.touchedReplaced >= MANY && (largestReplaced == null
                    || over(rec, 0, rec.walk, largestReplaced, 0, largestReplaced.walk))) {
                largestReplaced = rec;
            }
            keyNodesSum += rec.keyNodes;
            walkSum += rec.walk;
            if (cheap <= maxNodes && (largestCheap == null
                    || over(rec, 0, rec.cheap, largestCheap, 0, largestCheap.cheap))) {
                largestCheap = rec;
            }
        }

        /** Whether (a.keyNodes - lessA) / countA is over (b.keyNodes - lessB) / countB. */
        private static boolean over(Rec a, long lessA, long countA, Rec b, long lessB,
                long countB) {
            return b == null || (a.keyNodes - lessA) * countB > (b.keyNodes - lessB) * countA;
        }

        public void transExecuted(Db.ExecuteData x) {
            opKeys.clear();
            opDeletes.clear();
            touched.clear();
            replaced.clear();
            walk = -1;
            cheap = -1;
        }

        public void valueNodeCreated(ValueNode node, long[] key) {}
    }

    /** A transformation that gives the value v, null for a delete. */
    private static ValueTransformation give(final byte[] v) {
        return new ValueTransformation() {
            public byte[] transform(long transTime, byte[] in, byte[] previous) {
                return v;
            }
        };
    }

    /** A key transformation to 'key'. */
    private static KeyTransformation toKey(final long[] key) {
        return new KeyTransformation() {
            public void transform(Trans trans, int index) {
                trans.kvs[index].setKey(key);
                trans.writeKeyHashes[index] = Keys.hash(key);
            }
        };
    }

    /**
     * A database with reclaim on, at node size b, on a CutStream with the test's clock, and
     * its keys: key i is cold if i is a multiple of 3, written by the load only and then by
     * the steps' copies, else hot, put and deleted by the actions; of one segment or two, as
     * DbTesterDirtyCount's.
     */
    private static final class Run {
        final int b, n;
        final CoreTestClock clock = new CoreTestClock();
        long time = SEC;
        final Db db;
        final Probe probe;
        final Random r;
        final long[][] keys;
        final boolean[] live;
        final TreeMap<long[], Integer> order = new TreeMap<long[], Integer>(Keys::compareArrays);
        long refused, taken;
        int given = 0;          // the keys as given of the key transformations, for unique ones

        /** With 'names' null the keys of the class Javadoc, else the keys named. */
        Run(int b, int n, long seed, String[] names) {
            this.b = b;
            this.n = n;
            this.r = new Random(seed);
            clock.setTime(time);
            DbBuilder builder = Db.builder().testSetup(new CutStream()).clock(clock);
            db = (b == 8 ? builder.maxNodeSize8() : builder.maxNodeSize30()).start();
            probe = new Probe(db, b);
            Db.testHooks = probe;
            keys = new long[n][];
            live = new boolean[n];
            for (int i = 0; i < n; i++) {
                keys[i] = Keys.toSegments(names != null ? names[i]
                        : i % 2 == 0 ? String.format("k%05d", i)
                        : String.format("/p%03d/x%05d", i / 64, i));
                order.put(keys[i], i);
            }
        }

        /**
         * Reclaim on: a startup distance of 20 kB, a retain duration of a second, and steps
         * of the internal fraction f of the stream's growth. With 0.9 a commit carries a step
         * for every 11 kB or so that the stream grows, so that most records of a run carry
         * one (the default, a quarter, gives one for every 40 kB); with 0.001 no commit of
         * the test carries one, and the steps are those of the parts of maintain().
         */
        void reclaim(double f) {
            db.setStartupDistance(20000);
            db.setRetainDuration(SEC);
            db.setReclaimInternalFraction(f);
        }

        boolean cold(int i) {
            return i % 3 == 0;
        }

        byte[] value() {
            final byte[] v = new byte[20 + r.nextInt(20)];
            r.nextBytes(v);
            return v;
        }

        /** Executes tb's transaction as the workload 'what'; false if refused by 005-31. */
        boolean exec(String what, Trans.Builder tb, List<Integer> puts, List<Integer> deletes) {
            time += SEC / 20;
            clock.setTime(time);
            probe.what = "node size " + b + ", " + what;
            try {
                db.execute(tb.build());
            } catch (DbException e) {
                Assert.assertTrue(probe.what + ": " + e.getMessage(),
                        e.getMessage().contains("005-31"));
                refused++;
                return false;
            }
            if (probe.failure != null) {
                throw new AssertionError(probe.failure);
            }
            for (int i : puts) live[i] = true;
            for (int i : deletes) live[i] = false;
            taken++;
            return true;
        }

        /** The keys loaded in key order, 'batch' a transaction. */
        void load(int batch) {
            for (int i0 = 0; i0 < n; i0 += batch) {
                Trans.Builder tb = db.trans();
                List<Integer> puts = new ArrayList<Integer>();
                for (int i = i0; i < Math.min(n, i0 + batch); i++) {
                    tb.put(keys[i], value());
                    puts.add(i);
                }
                Assert.assertTrue("the load", exec("load", tb, puts, new ArrayList<Integer>()));
            }
        }

        /**
         * The keys of a window of w keys in key order: with 'near', the keys after the last
         * copy of the last record with a step, where the next step's copies are; else the
         * keys half the key space after them.
         */
        List<Integer> window(int w, boolean near) {
            final List<Integer> all = new ArrayList<Integer>(order.values());
            int at = 0;
            final long[][] last = probe.lastCopies;
            if (last != null && last.length > 0) {
                at = order.headMap(last[last.length - 1], true).size();
            }
            if (!near) at += n / 2;
            final List<Integer> out = new ArrayList<Integer>(w);
            for (int j = 0; j < w; j++) out.add(all.get((at + j) % n));
            return out;
        }

        /**
         * An action on the hot keys of a window of w keys: each put with the chance 'put' in
         * 100, else deleted with the chance 'delete' in 100 if it has a value; with 'mixed',
         * some of the deletes by a value transformation that gives null and some of the puts
         * through a key transformation from a key of one segment.
         */
        void action(String what, int w, boolean near, int put, int delete, boolean mixed) {
            Trans.Builder tb = db.trans();
            List<Integer> puts = new ArrayList<Integer>(), deletes = new ArrayList<Integer>();
            for (int i : window(w, near)) {
                if (cold(i)) continue;
                if (puts.size() + deletes.size() >= MAX_OPS) break;
                final int p = r.nextInt(100);
                if (p < put) {
                    if (mixed && r.nextInt(4) == 0) {
                        tb.put(Keys.toSegments(String.format("q%05d", given++ % 100000)),
                                toKey(keys[i]), value(), null);
                    } else {
                        tb.put(keys[i], value());
                    }
                    puts.add(i);
                } else if (p < put + delete && live[i]) {
                    if (mixed && r.nextInt(3) == 0) {
                        tb.put(keys[i], null, new byte[0], give(null));
                    } else {
                        tb.delete(keys[i]);
                    }
                    deletes.add(i);
                }
            }
            if (puts.isEmpty() && deletes.isEmpty()) {
                final int i = 1 + 3 * r.nextInt(n / 3);
                tb.put(keys[i], value());
                puts.add(i);
            }
            exec(what, tb, puts, deletes);
        }

        /** An action of k puts of hot keys anywhere, for one near the action's limit. */
        void large(int k) {
            Trans.Builder tb = db.trans();
            List<Integer> puts = new ArrayList<Integer>();
            Set<Integer> used = new HashSet<Integer>();
            for (int j = 0; j < Math.min(k, MAX_OPS); j++) {
                final int i = r.nextInt(n);
                if (cold(i) || !used.add(i)) continue;
                tb.put(keys[i], value());
                puts.add(i);
            }
            exec("a large action of " + puts.size() + " puts", tb, puts,
                    new ArrayList<Integer>());
        }

        /** A call of maintain(): its parts' records carry steps and no action's KVs. */
        void maintain() {
            time += SEC / 20;
            clock.setTime(time);
            probe.what = "node size " + b + ", a part of maintain()";
            db.maintain(Reclaim.MAINTAIN_MIN_BUDGET);
            if (probe.failure != null) {
                throw new AssertionError(probe.failure);
            }
        }

        /**
         * One round of the workloads: actions on a window of w keys, or wd where they delete;
         * a call of maintain() one round in 20; with kMax, actions of kMin to kMax puts too.
         */
        void round(int w, int wd, int kMin, int kMax) {
            if (r.nextInt(20) == 0) {
                maintain();
                return;
            }
            final int kind = r.nextInt(kMax > 0 ? 12 : 10);
            switch (kind) {
            case 0:
            case 1:
            case 2:
                action("puts where the step copies", w, true, 80, 0, false);
                break;
            case 3:
            case 4:
                action("deletes where the step copies", wd, true, 0, 85, false);
                break;
            case 5:
            case 6:
                action("puts and deletes where the step copies", wd, true, 45, 45, true);
                break;
            case 7:
                action("puts and deletes far from the step's copies", wd, false, 45, 45, true);
                break;
            case 8:
                action("one or two operations", 4, r.nextBoolean(), 30, 30, false);
                break;
            case 9:
                action("a wide window of puts and deletes", 4 * wd, true, 30, 50, true);
                break;
            default:
                large(kMin + r.nextInt(kMax - kMin + 1));
                break;
            }
        }
    }

    /**
     * One run: the load, then 'rounds' rounds of the workloads (Run.round), every record with
     * a plan checked by the probe as it is written. Returns the probe, with its figures.
     */
    private static Probe run(int b, int n, long seed, int rounds, int w, int wd, long limit,
            int kMin, int kMax) {
        final long saved = StoredTrans.recordLimit;
        final Run run = new Run(b, n, seed, null);
        try {
            run.reclaim(0.9);
            run.load(200);
            StoredTrans.recordLimit = limit > 0 ? limit : saved;
            for (int i = 0; i < rounds; i++) {
                run.round(w, wd, kMin, kMax);
            }
            final Probe p = run.probe;
            Assert.assertTrue("no failure: " + p.failure, p.failure == null);
            print(run);
            return p;
        } finally {
            Db.testHooks = null;
            StoredTrans.recordLimit = saved;
            run.db.close();
        }
    }

    /** The run's figures, with the system property dirtycountstep.print. */
    private static void print(Run run) {
        final Probe p = run.probe;
        if (!Boolean.getBoolean("dirtycountstep.print")) {
            return;
        }
        System.out.println("node size " + run.b + ", record limit " + StoredTrans.recordLimit
                + ": " + run.taken + " actions taken, " + run.refused + " refused; "
                + p.plans + " records with a plan, " + p.steps + " with a step ("
                + p.stepsOfParts + " of parts, " + p.stepsWithDeletes
                + " with deletes, " + p.stepsWithJoins + " with joins, "
                + p.stepsCheapFits + " whose cheap count fits, " + p.stepsOverLimit
                + " whose walk is over the limit), " + p.copies + " copies; "
                + p.touchedSum + " key nodes made dirty by the touches, "
                + p.touchedReplacedSum + " of them replaced, in " + p.stepsWithReplaced
                + " records; in all " + p.keyNodesSum + " key nodes got dirty, counted "
                + p.walkSum + "; top nodes at most " + p.maxTops
                + "\n  the largest got-dirty against the walk: " + p.largest
                + "\n  the largest with " + MANY + " touched nodes replaced or more: "
                + p.largestReplaced
                + "\n  the largest against a cheap count that fits: " + p.largestCheap
                + "\n  the largest of a plan without a step: " + p.largestNoStep);
    }

    /**
     * A run made for the count's tightest case with replaced nodes: every leaf that a step
     * touches full, with one KV to copy, so that the copy's klong cuts it in two, where the
     * count gives the leaf itself and two parts. Groups of g = b / 2 keys in key order, loaded
     * in transactions of whole groups, so that PE cuts each transaction's list into leaves of
     * one group each (the cut size); reclaim on, and a pass begun by a commit; then, with no
     * step in the commits, every key of a group but one of every 'every' groups put again
     * (each leaf compacted to its g live klongs and a time klong), and 'ins' new keys put into
     * each group in one transaction (b - 3 - g of them leave the leaf one klong short of
     * full); then calls of maintain(), whose parts' records carry the pass's steps, one KV to
     * copy in each group that has an old one.
     */
    private static Probe aligned(int b, int groups, int every, int ins) {
        final int g = b / 2;
        final String[] names = new String[groups * g];
        for (int j = 0; j < groups; j++) {
            for (int q = 0; q < g; q++) {
                names[j * g + q] = String.format("t%03d%02d", j, 4 * q);
            }
        }
        final Run run = new Run(b, names.length, 2900 + b, names);
        final Probe p = run.probe;
        try {
            Assert.assertTrue("a key of one segment", run.keys[0].length == 1);
            run.load(g * (MAX_OPS / g));
            run.reclaim(0.001);
            for (int i = 0; i < 20 && p.plans == 0; i++) {
                Trans.Builder tb = run.db.trans().put(run.keys[1], run.value());
                run.exec("a put, for the pass to begin", tb, new ArrayList<Integer>(),
                        new ArrayList<Integer>());
            }
            Assert.assertTrue("a pass begun: " + p.plans, p.plans == 1 && p.steps == 0);

            Trans.Builder tb = run.db.trans();
            int ops = 0;
            for (int j = 0; j < groups; j++) {
                for (int q = 0; q < g; q++) {
                    if (q == 0 && j % every == 0) continue;     // the group's KV to copy
                    tb.put(run.keys[j * g + q], run.value());
                    ops++;
                }
                if (ops + g > MAX_OPS || j == groups - 1) {     // whole groups a transaction
                    run.exec("the keys put again", tb, new ArrayList<Integer>(),
                            new ArrayList<Integer>());
                    tb = run.db.trans();
                    ops = 0;
                }
            }
            for (int j = 0; j < groups && ins > 0; j++) {
                for (int q = 0; q < ins; q++) {
                    tb.put(String.format("t%03d%02d", j, 4 * (q / 3) + 1 + q % 3), run.value());
                    ops++;
                }
                if (ops + ins > MAX_OPS || j == groups - 1) {
                    run.exec("the new keys", tb, new ArrayList<Integer>(),
                            new ArrayList<Integer>());
                    tb = run.db.trans();
                    ops = 0;
                }
            }
            Assert.assertTrue("no step in a commit: " + p.steps, p.steps == 0);
            long steps = -1;
            for (int i = 0; i < 1000 && steps != p.steps; i++) {
                steps = p.steps;
                run.maintain();
            }
            Assert.assertTrue("no failure: " + p.failure, p.failure == null);
            print(run);
            return p;
        } finally {
            Db.testHooks = null;
            run.db.close();
        }
    }

    /** What every run must have met, so that the comparison is of the case it is for. */
    private static void checkMet(String at, Probe p, int steps, int replaced, int joins,
            int parts) {
        Assert.assertTrue(at + ": records with a step, " + p.steps, p.steps >= steps);
        Assert.assertTrue(at + ": records with a step whose batch replaced a touched node, "
                + p.stepsWithReplaced, p.stepsWithReplaced >= replaced);
        Assert.assertTrue(at + ": records with a step and joins, " + p.stepsWithJoins,
                p.stepsWithJoins >= joins);
        Assert.assertTrue(at + ": steps of parts of maintain(), " + p.stepsOfParts,
                p.stepsOfParts >= parts);
        Assert.assertTrue(at + ": the largest", p.largest != null
                && p.largest.keyNodes <= p.largest.walk);
    }

    /**
     * At the release's record limit, node sizes 8 and 30: 1,500 and 6,000 keys, a third of
     * them cold, and actions of puts, deletes, value transformations to null and key
     * transformations on the hot keys where the next step copies (so that the batch splits,
     * compacts and joins the nodes that the step's touch made dirty), far from there, of one
     * or two operations, and calls of maintain(), whose parts' records carry a step and no
     * action's KVs. Every record's cheap count fits here, so the admission never walks; the
     * test compares with both counts. On 2026-11-30: 245 and 336 records with a step, in 212
     * and 295 of them touched nodes replaced, 6,433 and 4,786 nodes; the got-dirty key nodes
     * of all of them 9 and 6 percent of their counts, as a delete is counted four nodes a
     * level (bergdb 028-96).
     */
    @Nano
    public static void testCountCoversTouchedAndReplaced() {
        final Probe p8 = run(8, 1500, 2896, 300, 60, 60, 0, 0, 0);
        checkMet("node size 8", p8, 100, 50, 10, 5);
        final Probe p30 = run(30, 6000, 2897, 300, 200, 200, 0, 0, 0);
        checkMet("node size 30", p30, 100, 50, 5, 5);
    }

    /**
     * At a lowered record limit, 100 kB at node size 8 and 200 kB at node size 30
     * (ReclaimRoomTester's), so that the cheap count of most records is over the limit and
     * the admission walks, with actions of many puts near the action's limit, 7/8 of the
     * record limit (some refused by 005-31, which changes nothing): the record's room cuts
     * such a record's step to its first KV to copy or leaves it out (Reclaim.plan), and a
     * part's step keeps its first KV whatever the count (no part's record was over the limit
     * by the walk here). On 2026-11-30 the largest record whose batch replaced ten touched
     * nodes or more: at node size 30, an action of 95 puts with a step of 195 copies, 213 key
     * nodes against a count of 250, the limit 341 (bergdb 028-96).
     */
    @Nano
    public static void testCountCoversAtALoweredLimit() {
        final Probe p8 = run(8, 1500, 2898, 300, 60, 10, 100 * 1000, 40, 200);
        checkMet("node size 8", p8, 100, 50, 10, 5);
        Assert.assertTrue("node size 8: walked by the admission",
                p8.steps - p8.stepsCheapFits > 50);
        final Probe p30 = run(30, 6000, 2899, 300, 200, 12, 200 * 1000, 100, 480);
        checkMet("node size 30", p30, 100, 50, 5, 5);
        Assert.assertTrue("node size 30: walked by the admission",
                p30.steps - p30.stepsCheapFits > 50);
    }

    /**
     * The count's tightest case with replaced nodes (aligned()): at node size 30, 400 groups
     * of 15 keys, one KV to copy in every group and 12 new keys in each; every 16th group
     * only; and at node size 8, 500 groups of 4 with one new key each. On 2026-11-30 the
     * largest record, a part's with 117 copies at node size 30, has 389 key nodes in its
     * got-dirty set, 127 of them touched and replaced, against a count of 407: 96 percent,
     * where the key nodes that the batch writes are 262, 64 percent (bergdb 028-96). Checked
     * besides the count: that the run still reaches the case, the largest record at node size
     * 30 over three quarters of its count.
     */
    @Nano
    public static void testCountAtFullLeaves() {
        final Probe dense = aligned(30, 400, 1, 12);
        Assert.assertTrue("node size 30: steps, " + dense.steps + ", touched nodes replaced, "
                + dense.touchedReplacedSum, dense.steps >= 3 && dense.touchedReplacedSum >= 300);
        final Rec r = dense.largestReplaced;
        Assert.assertTrue("node size 30: the largest record over three quarters of its count: "
                + r, r != null && 4 * r.keyNodes > 3 * r.walk && r.keyNodes <= r.walk);
        final Probe sparse = aligned(30, 400, 16, 12);
        Assert.assertTrue("node size 30, every 16th group: touched nodes replaced, "
                + sparse.touchedReplacedSum, sparse.touchedReplacedSum >= 10);
        final Probe p8 = aligned(8, 500, 1, 1);
        Assert.assertTrue("node size 8: steps, " + p8.steps + ", touched nodes replaced, "
                + p8.touchedReplacedSum, p8.steps >= 3 && p8.touchedReplacedSum >= 300);
    }
}
