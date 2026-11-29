028-90. Fix: the review of 028-83 and O1: maintain() and interrupts, a stop's flush, older own keys over L9, InterruptStress without maintain()
===============================================================================================================================================

Status: done (2026-11-29), on the branch `028-90`, to land.
Kind: Fix. Frans: none.
Created 2026-11-29 by Frans Lundberg.

What: an independent review of 028-83 (the interrupt flag in
`Db.giveWayToWriters`; `DbStoppingException` at a stop) and of 031-06's
O1 (L9, the cap of 1,024 bytes on BergDB's own long keys), 2026-11-29,
found both sound, with four findings of S4:

1. `Database`'s class section "Interrupts" says that every call but
   three ignores an interrupt until it is done. `maintain()` is not
   among the three, yet it throws a `StreamIoException` (cause
   `InterruptedIOException`) when its sync of a cut's table finds the
   flag set; its `@throws` says so, and so does 028-83's readme, which
   also says that it ignores an interrupt until it is done. Since the
   flag is set again after each wait (028-83), a call made with the flag
   set ends at its first sync of a cut's table. The section should name
   `maintain()`, and so should `Db`'s Javadoc where it states the same.
2. `Database.stop()` and `maintain()`, and `Db.maintain()`, say that the
   parts that ran stay written and that the database has not failed.
   With a real I/O fault during the stop, the buffered records can be
   lost, and only `close()` reports it (the review's probe
   `Rev83StopFault`, its mode 2). One clause makes it exact: as for any
   transaction that has returned, what a stop's final flush did not make
   durable is reported by `close()`.
3. A stream of record format 9 from before L9 (written only by tests, on
   `main` from 2026-11-27 to 2026-11-28) may hold own keys over 1,024
   bytes: reclaim copies them and a start reads them, but BergDB's own
   calls can no longer delete or overwrite them (`deleteLongKey` and
   `putLongKey` throw `IllegalArgumentException`); for a Pub index
   entry, `IndexManager.startCleanup` would end on that exception with
   its marker kept, and every start would retry it. No stream that the
   Pub wrote can hold such a key (its longest own key is 496 bytes).
   024-17's L9 should say so, and 031-06's section 8 where it states
   what an older stream may hold.
4. `InterruptStress` (`java/stress`, step 9 of `level3.sh`) has no
   `maintain()` worker, so 028-83's handling of the flag under
   interrupts is gated by one unit test only
   (`ReclaimMaintainTester.testInterruptedCallWaits`).

Why: the Javadoc and the items must say what the code does (027 and
028's rules); a mechanism under interrupts needs the stress harness
that `level3.sh` gates.

Frans: none.

Done when: the Javadoc of `Database` ("Interrupts", `stop()`,
`maintain()`) and of `Db` (`maintain()`, `giveWayToWriters()`), 024-17's
L9 and 031-06's section 8 state findings 1 to 3; `InterruptStress` has
a `maintain(budget)` worker in its style, with its checks (the flag
kept by every call; every exception one that the Javadoc allows), its
counts on the line that `level3.sh` prints, and the step's time
unchanged; no behaviour of the product changed; `java/before-commit.sh`
prints `BEFORE COMMIT OK` and `java/stress/level3.sh` `LEVEL 3 OK`.

First step: `Db.maintain`, `Db.syncForCut`, `StorageManager.sync`, and
the worker class of `InterruptStress`.

Found by: the review of 028-83 and O1, 2026-11-29.


Result
------

On the branch `028-90` (2026-11-29). Javadoc, items and the stress
harness only; no check, no message, no stream byte and no API method
changed.

* **1. maintain() and interrupts.** `Database`, "Interrupts": maintain()
  ignores an interrupt in its parts and in its wait for commits, and
  ends on it only at a sync of a cut's table that waits, which it makes
  when the table is not yet durable: a `DbException` (a
  `StreamIoException` whose cause is an `InterruptedIOException`), the
  parts that ran written and the cut made later; as the flag is kept
  through the call, a call made with the flag set ends at its first such
  sync. `Database.maintain()`'s `@throws` the same (interrupted during
  the sync of a cut's table, or before it). `Db.maintain()`'s `@throws
  StreamIoException` and `Db.giveWayToWriters()` the same. The mechanism
  from the code: `StorageManager.sync` waits only while the durable
  length is short of the cut's, and `Object.wait` throws at once when
  the flag is set; `Db.syncForCut` throws that `StreamIoException` as it
  is. 028-83's readme, section 2, a dated correction.
* **2. A stop's final flush.** `Database.stop()` (maintain() at a stop),
  `Database.maintain()`'s `@throws IllegalDbStateException` and
  `Db.maintain()`'s `@throws IllegalDbStateException`: the parts that
  the call ran before the stop are kept as transactions that have
  returned are; what the stop's final flush does not make durable, as
  at an I/O error, `close()` reports.
* **3. Older own keys over L9.** 024-17, L9: such a stream is of record
  format 9, written before L9 by tests only, on `main` from 2026-11-27
  to 2026-11-28; no stream that the Pub wrote holds such a key, and
  2026.7 opens no stream of an earlier format; in such a stream reclaim
  copies the key and a start reads it, but BergDB's own calls cannot
  delete or overwrite it, and a Pub index entry's cleanup would end on
  the exception with its marker kept, retried at every start. 031-06,
  section 8: a dated paragraph, what an older stream may hold (its
  option (b) said "databases of 2026.5 to 2026.7 may hold longer keys";
  2026.7 opens no database of 2026.5 or 2026.6, A3).
* **4. InterruptStress's maintainer.** A fifth worker, `maintainer`,
  calls `maintain(budget)` without a pause, the budget 100, 1,000 or
  10,000 at random (seed 2), beside the writer, the three readers and
  the restarts, and the interrupter sends to it as to the others. Each
  call goes through the workers' `call()`, which checks that the flag is
  set after a call that had it or got an interrupt. The exceptions
  allowed, from `Db.maintain()`'s Javadoc: a `StreamIoException` only
  with an `InterruptedIOException` as its cause (the sync of a cut's
  table); a `DbStoppingException` only on a database that is no longer
  active (the restart's `close()`), with or without the storage's
  `StreamIoException` as its cause; anything else, a
  `DbFailedException` among them, fails the run. After a refusal the
  worker waits, yielding, for the restarted database. The run fails too
  if no `maintain()` call had an interrupt. The line that `level3.sh`
  prints adds "maintain() calls N, M of them with an interrupt, S ended
  by one at a cut's sync, R refused at a restart (C with the storage's
  exception as the cause)". The run's time is still its argument (60 s
  in `level3.sh`, 10 s quick). Budgets of 100 to 100,000, as the
  review's probe `Rev83Interrupts` used, gave fewer calls with an
  interrupt in 10 s (104 of 2,985 calls; with 100 to 10,000, 196 of
  5,132): a call of 100,000 waits long beside the writer (031-08, UA-7)
  and takes thousands of interrupts as one call.
  `level3.sh`'s header, step 9, names the worker.


Gates
-----

On F53 beside other sessions' runs, 2026-11-29, on the branch rebased
onto `main` at `cacfb641`, at its first commit (all but this section):

* `java/before-commit.sh`: BEFORE COMMIT OK (76 s; unit 1,783 tests, f
  98).
* `java/stress/level3.sh`: LEVEL 3 OK (07:19 to 07:32); InterruptStress:
  "60 s, 13350386 calls, 376683 of them with an interrupt, the flag kept
  by all; syncs ended by an interrupt 34665; reads expired by a cut 0;
  restarts 17; storage threads interrupted 592; maintain() calls 37950,
  1175 of them with an interrupt, 446 ended by one at a cut's sync, 17
  refused at a restart (10 with the storage's exception as the cause);
  first available lookup time 34393000002".


Log
---

2026-11-29. Registered by lead-1127 from the review of 028-83 and O1;
taken by an agent of lead-1127, in a clone, branch `028-90`.

2026-11-29. Built: the Javadoc, the items and InterruptStress's
maintainer.

2026-11-29. The gates passed (above), on the branch rebased onto
`main` at `cacfb641`; to land.
