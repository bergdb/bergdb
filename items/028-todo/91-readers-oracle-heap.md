028-91. Fix: Readers (a5) ran out of a heap of 2 GB: its oracle kept every version since the start
===================================================================================================

Status: done (2026-11-29): the app's oracle, not BergDB; the oracle
now keeps a window of transactions and anchors; on the branch `028-91`,
to land.
Kind: Fix. Frans: none.
Created 2026-11-29 by Frans Lundberg.

What: the soak round 30 of the user apps (`sh java/stress/apps.sh soak
30`, on `main` at `cacfb641`, 2026-11-29) had one failure, 024-26's
Readers (`java/stress/apps/a5-readers`) at seed 3012, node size 30,
5,000 keys, 60 s, 3 readers, a retain duration of 1,000 ms:
"Terminating due to java.lang.OutOfMemoryError: Java heap space",
exit 3, in the JVM's `-Xmx2g -XX:+ExitOnOutOfMemoryError`. The same
app passed in the round at seeds 3001 and 3002 (node size 8, retain 0),
3011 (node size 30, retain 1,000) and 3002 (20,000 keys), with 142,098,
142,452, 155,989 and 62,945 transactions.

Why: a heap that BergDB holds beyond what its documents allow would be
a product bug, priority 1; an app that needs more heap the faster the
machine is a functional test whose result depends on speed, which
028-23 does not allow.

Frans: none.

Done when: reproduced; the heap's holder found in a dump or class
histograms; the heap of the run compared on release 2026.6 and on
`main` before and after 031-06; the cause fixed where it is, with a
test of the fix by counts of the heap, not by an OutOfMemoryError's
timing.

First step: the command with seed 3012 on a clone's build, with
`-XX:+HeapDumpOnOutOfMemoryError` and class histograms.


Result
------

**Reproduced.** The round's command, on the release jar of `754ae4ad`
(`main` then; `java/src` as at `cacfb641` but for Javadoc), in a clone
of its own, 2026-11-29, F53 under other sessions' load:

* alone (no other JVM of this work): 3 OutOfMemoryErrors in 3 runs, at
  56 to 61 s; a run of 75 s too, at 61 s, with its heap dump;
* beside a second JVM of the app: 0 in 3 runs (137,252 to 141,910
  transactions in 60 s), the heap after the last full GC 1,741 to 1,841
  MB of 2,048.

So it fails when the writer is fast enough; a second JVM beside it
slowed the writer below that.

**What held the heap: the app's oracle.** The dump at the
OutOfMemoryError of the run of 75 s, counted by a small HPROF reader
(not kept): 5,470,327 `Common$K`, one key each of the oracle's
`Common.Model.hist`, each with its `ConcurrentSkipListMap` (5,470,099,
and as many `LongAdder`s), 17,099,409 skip-list nodes (the versions),
11,493,083 byte arrays (keys and values); BergDB's classes 19,357
objects with 0.9 MB of fields. The class histograms of `jcmd
GC.class_histogram` at 20, 40 and 55 s of a run of 60 s: 794, 1,410 and
1,853 MB live, of which the oracle's maps 619, 1,120 and 1,456 MB and
byte arrays 150, 263 and 342 MB; BergDB's classes 1.0, 0.9 and 1.2 MB.
One run's OutOfMemoryError was thrown in `Common.verifyGets`, at its
copy of the oracle's 5.5 million keys into a list.

**Cause.** Readers never pruned its oracle: it kept every version of
every key since the start, and each load writes new keys (a counter),
so the oracle grew by about 13 kB a transaction (1,853 MB at 141,910
transactions) for the whole run. The run is 60 s long, so the heap it
needs grows with the writer's speed: alone on F53 the writer reaches
the 2 GB before 60 s. The runs at node size 8 with retain 0 were near
the edge too: seed 3001 alone, 135,349 transactions, 1,876 MB after
its last full GC.

**Comparison** (the same app's sources compiled against each jar, seed
3012, two runs at a time; transactions in 60 s, the heap live at 55 s,
BergDB's classes in it):

* release 2026.6: 141,231, 1,826 MB, 0.8 MB;
* `a9d87266` (`main` before 031-06's merge `5b88cc80`): 137,808,
  1,766 MB, 1.1 MB;
* `96daa4bb` (031-06's landing step 3, the pace): 138,643, 1,750 MB,
  1.2 MB;
* `754ae4ad`: 141,910, 1,853 MB, 1.2 MB.

The heap did not change, so there was nothing to bisect (`a20b0034`,
built, was not run).

**Judgment: the app's own oracle**, not a product bug and not a heap
too small for the workload. BergDB's share stays within what
`Database`'s Javadoc says the heap depends on (the startup distance,
here 400 kB, and the cache budget): about 1 MB of its classes with the
3 MB budget of the even seeds, and 12 to 59 MB, flat, with no budget
(the odd seeds).

**The fix** (`java/stress/apps/a5-readers/Readers.java`; `Common` is
unchanged): the oracle keeps the history of the last 5,000 to 10,000
transactions. Every 5,000 transactions the writer prunes it to the
window's first time (`Common.Model.prune`) under a write lock; a
reader holds the read lock from its choice of a time to the end of its
check, so that no check sees a history pruned under it, and chooses its
time among the window's transactions. The scan of the latest state
waits for the writer outside the lock and compares inside it, unless
its time is before the window by then. Older states are read at
anchors: the whole state at the time of one transaction in 10,000, at
most 16 (when full, every other one is dropped and the spacing
doubles, so that they span the run), each an oracle of its own; with a
retain duration most of them are cut, which is checked as before. The
count of transactions is the writer's own; the OK line also gives the
reads at anchors. `java/stress/apps.sh`'s header says so.

The test of the fix, by the heap's counts (class histograms at fixed
times):

* seed 3012, 60 s, beside a second JVM: 169,403 transactions, 107, 125
  and 141 MB live at 20, 40 and 55 s; 4,846 checked reads (2,695 full
  scans), 1,726 cut, against 1,928 (1,099) and 598 before;
* seeds 3012 and 3011, 180 s: 471,551 and 450,144 transactions, 112 to
  171 MB at 60, 120 and 175 s;
* seed 3001, node size 8, retain 0: 120,081 transactions, 225 to 283
  MB, of which BergDB 58 MB (no cache budget); 347 reads at anchors, as
  far back as the run's start, none cut;
* seed 3002, 20,000 keys, beside the old app at the same seed: 40,805
  transactions and 249 MB at 55 s, 2,162 checked reads; the old app
  41,296, 1,102 MB and growing, 1,532.

The heap is now bounded by the window and the anchors, whatever the
run's length and the machine's speed.


Log
---

2026-11-29. Registered and taken by an agent of the lead (013-04),
from the soak round 30's failure; a clone of its own, branch `028-91`.

2026-11-29. Done by that agent: reproduced, the heap's holder, the
comparison and the fix as above. `java/src` is unchanged. Gates on the
branch (on `main`'s `754ae4ad`): `java/before-commit.sh` printed
`BEFORE COMMIT OK (83 s)`; `ONLY=a sh java/stress/apps.sh soak 30`
printed `APPS OK`, its Readers runs at seeds 3001 and 3002 (node size
8, retain 0: 155,359 and 149,338 transactions, 438 and 451 reads at
anchors) and 3011 and 3012 (node size 30, retain 1,000 ms: 209,338 and
215,220 transactions, 1,843 and 1,641 cut reads).
