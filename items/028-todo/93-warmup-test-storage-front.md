028-93. Fix: testWarmupBeforeTheLock compared where the storage begins
======================================================================

Status: done (2026-11-30): a test bug, not a product bug; the test
compares the stream from the first available position, and a new test
covers the case without depending on timing; on the branch
`028-93-warmup-bytes`.
Kind: Fix. Frans: none.
Created 2026-11-30 by Frans Lundberg.

What: `java/before-commit.sh` failed once on 2026-11-30 at 11:47, on
main's `f736274b` with a Javadoc-only commit on it, with a load average
of about 17 (night.sh running beside it), in
`Reclaim.Tester.testWarmupBeforeTheLock` (031-06, landing step 3):
"Expected 3786152, got 3832976" at `Reclaim.java:4190`. It passed in
the other runs of the day on the same code (028-89's gates, Codex's run,
an agent's run). The test runs the same workload twice, without and
with the warm-up of a step's reads before the write lock
(`Maintenance.warmup`): every object evicted after every transaction, a
test clock, the startup distance 2,000 bytes, the retain duration 1 s,
3,000 puts on 200 random keys and `maintain(200)` after every 97th, then
a sync; it asserts the same stream, byte for byte. Line 4190 is its
second assertion, the two `CutStream`s' `getFirstPos()`, where the
storage begins; the first, the lengths, had passed.

Why: a stream that depends on timing would break P2 (010-01; 031-05:
what is appended is decided by the stream so far and the actions); a
test that depends on it fails at random.

Frans: none.

Done when: the failure reproduced; its cause found, a product bug (the
bytes depend on timing) or a test bug (the test compares what may
differ by design); fixed, with a test that fails before the fix and
does not depend on timing; `java/before-commit.sh` prints `BEFORE
COMMIT OK`, and `java/stress/level3.sh` passes if the product code
changes.

First step: run the test alone, many times, under load, and compare the
two streams where they first differ.


Reproduction
------------

A probe in `bergdb.core` (not committed) ran the test's workload, both
passes, in a loop and printed each pass's length, first position, first
available position and a digest of its bytes; on a difference it kept
both streams. Six JVMs at once beside night.sh (load average 25 to 45):

* `f736274b` without TransCheck: 439 iterations, none differed.
* `f736274b` with TransCheck on (`-Dtranscheck=1`, as `before-commit.sh`
  runs the unit tests): 2 of 900 differed.
* `fb192cf2` (before 028-89) with TransCheck on: 11 of 840 differed. So
  028-89 is not the cause; the test is as old as 031-06's landing step
  3, and its stream on `fb192cf2` is the same as on `f736274b`.

In all 13 the two passes had the same length, 4,062,688 bytes, and the
same bytes over the part that both kept; only the first position
differed: 3,691,304 or 3,786,152 in one pass, 3,832,976 in the other,
as in the before-commit failure (3,786,152 and 3,832,976). Why it
appeared with TransCheck on only was not looked into.


Cause
-----

The bytes are the same; where the storage begins is not, and need not
be. A cut that a record decides (`Reclaim.planCut`, `applyCut()`) moves
the first available position at once, in the stream (the table that
the record stores), so a start reads it back; the cut of the storage,
the `pretruncate` that drops the front, waits until that record is
durable (`Reclaim.cutIfDurable()`, since 2026-10-13: else a crash could
lose the table and the meta block after the front is gone). It is made
at the first record after that (`apply()`), in `maintain()` after the
sync of the cut's table, or at a start (`initFromDb()`); a newer
decision before it replaces it (`applyCut()`). The write buffer (10 ms
in the tests' setup) is written by its own thread, so which record
first sees the table durable depends on timing; after the test's last
record nothing makes the last decided cut, and the storage then begins
at an earlier cut. In the failure, the run without the warm-up ended
with the cut at 3,832,976 decided and not made.

So a test bug: the test compared the storage's first position, which
depends on when the write buffer wrote, where P2 holds the stream's
bytes. What decides the bytes appended is the first available position
(`firstAvailablePos`, set by the decision), never the storage's first
position. Two runs of the same workload with forced extremes of the
buffer (below) give the same length, first available position and bytes
from it to the end, and different first positions of the storage: at
3,000 puts 3,832,976 with a sync after every action, 3,691,304 with a
buffer that writes only at syncs.

The other tests that compare two streams already do it this way:
`Eviction`'s twins from the larger of the two first positions
(`sameBytes`), `ReclaimMaintainTester` by `getFirstAvailablePos()` and
the bytes after a call.


Fix
---

`java/src/bergdb/core/Reclaim.java`, tests only:

* `Tester.assertSameStream`: the same length, the same first available
  position (`Db.getFirstAvailablePos()` after the last sync), each
  storage beginning at or before it, and the same bytes from it to the
  end. `testWarmupBeforeTheLock` uses it instead of comparing
  `getFirstPos()`; its workload is now `warmupWorkload`, unchanged.
* `Tester.testSameStreamWhenTheBufferWritesLate`, new: the same workload
  with 1,000 puts, twice, with a buffer of 64 MB and a buffer time of
  1,000 s, so that the buffer writes only when a sync waits
  (`BufferedStream.flushSoon`) and nothing depends on its thread's
  timing: once with a sync after every put and every `maintain()` call,
  once with no sync but the calls' own and the last. The storages begin
  at 1,154,400 and 1,045,864, the first available position 1,154,400 in
  both; the test asserts that they differ, where the old comparison
  fails every time, and `assertSameStream()`. 2.0 to 2.5 s at a load
  average of 30 to 45.


Log
---

2026-11-30. Registered by lead-1130 from `before-commit.sh`'s failure of
11:47.

2026-11-30. Done by an agent of lead-1130 (branch `028-93-warmup-bytes`,
on main's `f736274b`): the reproduction, the cause and the fix above.
The two tests, fixed, in a loop in six JVMs with TransCheck on beside
night.sh (load average 23 to 45): 720 iterations, none failed. Gates:
`BEFORE COMMIT OK (118 s)` (unit 1,787 tests, f 98, demos 14), twice,
beside night.sh. No product code changed, so no `level3.sh`.
