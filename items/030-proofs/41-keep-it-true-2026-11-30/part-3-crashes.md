# 030-41, part 3. Crashes, restarts, eviction and the storage

Written 2026-11-30, for 030-41 ("keep it true"). An audit, not a
repair: no file of `java/` or `lean/`, no statement, and neither 030-26
nor 030-38 is changed. The proposed edits are in section 5, each under
its finding.


# 1. What was audited, and how

* **The texts.** 030-26: sections 2.3 and 2.4, and what sections 1, 2,
  3.1, 4 ("The platform"), 5 (items 2, 3, 5, 9 and 13; of item 4 the
  eviction readers' tests and InterruptStress) and 6 say of a crash, a
  start, eviction, the storage, sync and durability. 030-38: section
  2.2 (G3 to G5), G12, the tests of G13 and G14, links 9 and 13 of
  section 3, and item 12 of section 4.
* **Against** `main` at `d2cdada7` (2026-11-30), and the changes from
  the tag `release-2026.6` (`32973c8a`, the commit `bbcd802f`,
  2026-11-23) to it in `java/src/bergdb/storage`,
  `java/src/bergdb/stream`, `DbStarter.java`, `Eviction.java`,
  `Db.java` and `lean/`, with the items those changes cite.
* **How.** By reading, with `git` and `grep`; nothing was built or run.
  Each fact says where it was read:
  * (Lean) a file of `lean/`;
  * (code) a file of `java/src`, the method named;
  * (script) a script of `java/`;
  * (report) the report of `java/night.sh` of 2026-11-30, 11:40, on
    `f736274b`, or of `java/week.sh` of 2026-11-29, 19:13, on
    `d6d7ad69`;
  * (item) taken from an item and not checked further.
* **Words** as 030 uses them (006-26): proved, reduced, tested.
* **Not proposed here:** a model of the storage. It is under review
  (035-03, 035-10; 028-77).


# 2. The model of a crash and a start, and Java's start today

## 2.1 The model

* **Records, not bytes** (Lean). A stream is a list of records
  (`SIS/Stream.lean`: `abbrev Stream (V T : Type) := List (Record V
  T)`). A crash after transaction k keeps the first k + 1 records and
  nothing else: the theorems speak of `(SIS.run h.spec al
  h.ts).S.take (k + 1)` (`full_recovery`, `Contract/BridgeFull.lean`;
  `crash_java_reads`, `Contract/RecoverJavaTheorems.lean`;
  `pe_crash_reads`, `Contract/Proof/PeFullProved.lean`; `SIS.T1_crash`,
  `SIS/Theorems.lean`). So the model's crash relation is: a prefix of
  whole records, at least the first.
* **A start that never refuses** (Lean). `SIS.startup`
  (`SIS/Startup.lean`) is a function of that list; it has no failure.
* **No byte of the storage is in the model** (Lean, by `grep`): no
  torn record, no zeros, no stream file, no directory, no force. Meta
  blocks appear once, in a comment on sizes (`SIS/Bound.lean`).
* **So the model did not have to change** with what a start does to
  the bytes, and it did not: of the 18 files of `lean/` changed since
  the tag, none is of this part. They are the checkers
  (`Check/Steps.lean`, `Check/Tree.lean`, `Check/TreeRun.lean`,
  `TraceCheck.lean`, `TreeCheck.lean`, `ContractCheck.lean`), the
  dirty-node bound (`SIS/Tree/Bound.lean`), reclaim's steps and values
  (`Contract/ReclaimSteps.lean`, `ReclaimValues.lean`, their examples,
  `Complete.lean`, `Trace.lean`), `Axioms.lean`, `statements.pin`, two
  scripts and the README. `SIS/Stream.lean`, `SIS/Startup.lean`,
  `SIS/Phys.lean`, `SIS/Handle.lean`, `Contract/BridgeFull.lean`,
  `Contract/Recover*.lean` and `Contract/Proof/PeFullProved.lean` are
  as at the tag (`git diff --name-only`).
* **What follows for the audit.** Everything between the files and
  "the first k + 1 records, whole" is Java's and the environment's,
  and is tested, not proved: which bytes are the stream, which records
  a start takes, and whether it starts at all. That is 030-26's
  section 4, "The platform", and section 5, items 2, 3, 5 and 13. The
  changes since the tag are all on that side.

## 2.2 Java's start on `main` today

Since the tag, `RecoverableStream.java` grew by 2,221 lines and
`FileStream.java` by 1,644, tests included (`git diff --stat`). A
start now does this, in order (code: `FileStream`'s constructor and
class Javadoc, `zeroTailLength()`, `DbFile.cutZeroTail()`;
`Db.startInner()`; `RecoverableStream.recover(RecordCheck, boolean)`
and `walkTail()`; 035-07, section 4, describes the same at
`203ba91d`):

1. **The files.** The stream is the files after the last gap in their
   sequence; the files before a gap are leftovers, not read (028-66,
   option C, `e848c58f`, 2026-11-27). A run of zero bytes of at most
   8 MB at the end of the last file is left out of the stream; the
   file is cut there at the first append, and forced (028-60, part 2,
   `ac33aa93`, 2026-11-27). A longer run is left in.
2. **Refusals before recovery** (`Db.startInner()`): a `created.txt`
   that names another database ID than the stream's first meta block
   (028-81, `710ae35e`); a stream that holds only zeros or a part of a
   creation, refused as a database that lost bytes when `created.txt`
   is there, else as a creation that did not complete (028-80; 028-88,
   `c2b1c826`); another node size than the last valid meta block's.
3. **Recovery reads before it writes** (`recover()`). A meta block is
   the stream's only if it holds the position it is read at and the
   database ID of the stream's first block (028-67, C3, `b0aac3a9`,
   2026-11-27; meta block version 156). The leftovers must each begin
   with a block of this database, else the start is refused (028-66).
   `walkTail()` walks the records from the one that the last valid
   block names to the end, reading only: sizes, last bytes, each
   committed record's header check (by 028-67 a CRC-32C over the
   database ID, the position and the header, 24 bits), the last
   committed record parsed whole, and the meta block positions after
   the last valid block (028-79). A tail that is not the stream's own
   records is refused with a `BadTailException` that names P, where
   the stream's records end, and the way out: a person keeps a copy
   and cuts the stream at P (028-67, C1).
4. **Recovery's writes are held.** The completion of a meta block that
   the end cuts and of a torn last record, as an aborted one, is kept
   in memory until the start's last check has passed
   (`nodeStream.writeRecovery()`, after `reclaim.initFromDb()`; 028-70,
   `2b134c37`, 2026-11-28). A refused start has written nothing.
5. **The front.** A stream that begins after reclaim's cut lacks
   bytes, and is refused (`Reclaim.StreamAfterCutException`; 028-66).

At the tag (code, `RecoverableStream.recover()` at `release-2026.6`) a
start searched for the last valid meta block, with no check of its
place or ID, completed a cut block and a torn record and wrote them,
and the Core's checks came after. It refused a tail of zeros (RB-012)
and most tails of other bytes too, by those later checks and with
other messages (035-02, section 10).

## 2.3 Each outcome against the model

* **A cut record** (the prefix; as at the tag). Completed as an
  aborted record by appending; the model's records are the whole ones
  before it. Inside the crash relation.
* **A tail of zeros, cut** (028-60). The layers above `FileStream` see
  a stream cut short. Inside the crash relation, given that no record
  that a sync returned for lies in the zeros: argued from the format
  (a committed record and a valid meta block end in the byte 10;
  `FileStream`'s Javadoc), measured (035-01, 6.1: in all 35 zeroed
  files no earlier, forced write lost a byte) and tested (section 3,
  P20).
* **A tail refused** (028-67, 028-79; at the tag too, later in the
  start and with other messages). Outside the model: its start never
  refuses. No limit of 030-26 or 030-38 states it (K1.1).
* **A gap taken** (028-66). The start cuts at reclaim's cut, which it
  reads from the stream; the front lies at or before it. That is the
  model's start from a cut stream, given that the cut's record is on
  the device before a file is deleted (argued in 028-66, section 5.4,
  and `AppendOnlyStream`'s "CRASHES"; tested by the power-loss
  tester's images with a gap). The cut theorems themselves are
  another part of 030-41.
* **A gap, a leftover or a front refused** (028-66). Files put in or
  lost by hand or by the storage. Outside the model; under 030-26's
  "Damaged bytes are detected on a best-effort basis only" in
  substance, though that sentence speaks of bytes, not of files.
* **A creation refused** (005-33, 028-18; at the tag too). A crash
  during the creation leaves fewer than the creation's records; the
  start throws `DatabaseNotCreatedException` and says to remove the
  files. Outside the model, whose crash keeps at least the first
  record; not stated in 030-26 (K2.7).
* **The held writes** (028-70), **the ID in `created.txt`** (028-81,
  028-88): they change when a start refuses, not which records it
  takes.


# 3. Verdicts

One line of verdict for each claim, then its evidence. "P" numbers are
this audit's, for the counts.

## 3.1 030-26

**P1. Section 1: "this holds after a crash, after restarts, while data
is dropped from memory and read back", and "proved, given that a start
reads whole records (2.3)".** Holds as stated.

* The theorems of 2.3 and 2.4 stand, about an unchanged model (P5, P6,
  P8; section 2.1).

**P2. Section 1: "After a crash, the database is as it was after the
last transaction whose record the storage kept whole."** Not covered
since 035-01 and 035-02 (2026-11-26).

* The sentence takes a start for granted. A start refuses a tail that
  is not the stream's own records (since 028-67 before it writes, with
  the position to cut at; at the tag by later checks), and such tails
  are known since 035-01 and 035-02 after a kill of the process on
  APFS (K1.1). The database is then not there until a person cuts the
  stream at P. Zeros of at most 8 MB no longer stop a start (028-60).
* Missing: a stated limit (K1.1).

**P3. Section 1: "that the storage keeps every synced record whole,
with hard sync, its default, is tested (section 4, "The platform")".**
Holds as stated.

* (item) 035-01, section 6.1: in every zeroed file the first wrong
  byte is in the last write; no earlier, forced write lost a byte.
  031-02, F1: every transaction that a sync had returned for was
  intact. (script, report) item 2's tests run and pass (P13).

**P4. Section 2: "The stream. BergDB's only durable storage, appended
to and never changed".** Holds, the text is stale.

* True of the stream as the layers above `FileStream` see it.
* Stale in two places (K2.3): since 028-60, part 2, the first append
  after an open that left a tail of zeros out truncates the last file
  where the zeros begin (code: `DbFile.cutZeroTail()`,
  `FileStreamIo.truncate()`), the one place where a file's bytes are
  written twice (`FileStream`'s Javadoc, "A backup by a copy of the
  files"); and `created.txt` is a second durable file of the Core,
  whose database ID decides a start since 028-81 and 028-88 (code:
  `Db.refuseCreatedTxtOfAnotherDatabase()`,
  `refuseIncompleteCreation()`).

**P5. 2.3, first sentence: "A start reads the tail of the stream and
builds the DAG from it; older nodes are read when a read first reaches
them", with `MeetsFull` by `Contract.PE.pe_full`.** Holds, the text is
stale.

* (Lean) `pe_full`, `Contract/Proof/PeFullProved.lean`, premises as
  030-26, 2.6, states them; `Axioms.lean`, line 144.
* Stale: it does not say that a start first decides what the stream
  is and may refuse (section 2.2; K2.4).

**P6. 2.3, first bullet: `full_recovery`, `Contract.PE.pe_crash_reads`,
`crash_java_reads`.** Holds as stated.

* (Lean) `full_recovery`, `Contract/BridgeFull.lean`: from `MeetsFull`
  and Java's still-dirty test, for k up to the history's length, the
  startup from the first k + 1 records gives back every node of the
  run after transaction k, D, and the tree after k. `pe_crash_reads`,
  `Contract/Proof/PeFullProved.lean`. `crash_java_reads`,
  `Contract/RecoverJavaTheorems.lean`: with `HoldsView`, Java's reads
  at every t up to k, read with the top that the startup's structure
  holds. `Axioms.lean`, lines 73, 145 and 106. The three files are as
  at the tag.
* "A crash that keeps the stream up to the record of transaction k"
  is the model's crash relation (section 2.1), as stated.

**P7. 2.3, second bullet: `full_restart`, `restart_java_reads`.** Holds
as stated.

* (Lean) `Contract/BridgeFull.lean`, `RecoverJavaTheorems.lean`;
  `Axioms.lean`, lines 74 and 107; unchanged.
* For Java: (script, report) RestartInvariance, the same stream byte
  for byte with and without restarts, runs in `level1.sh` to
  `level4.sh` and passed on 2026-11-30.

**P8. 2.3, last paragraph: `HoldsView` and `TopFrom`, tested as item
13.** Holds as stated.

* (Lean) `HoldsView`, `Contract/RecoverJava.lean`; `TopFrom`,
  `Contract/RecoverCut.lean`. `TopFrom` is a premise of
  `evict_java_reads`, `handles_java_reads` and `lazy_java_reads`
  (`Contract/RecoverCutTheorems.lean`); `crash_java_reads` and
  `restart_java_reads` read with the startup structure's own top
  (`topOfP`) and have `HoldsView` only. As at the tag.

**P9. 2.4, eviction: `full_eviction`, `evict_java_reads`,
`lazy_java_reads`.** Holds as stated.

* (Lean) `Contract/BridgeFull.lean`; `RecoverCutTheorems.lean`;
  `Axioms.lean`, lines 75, 115 and 117; unchanged.
* (code) Eviction's mechanism did not change: `Eviction.java`'s diff
  since the tag is one test (`testReclaimWithMisses`, a longer run
  until the first cut); `Cache.java`, `Cache3.java`, `Residents.java`
  have no diff. In `Db.java` the calls `x.startupPos.releaseForEvict()`
  and `eviction.afterTransaction(this)` moved with the commit's code
  for 031-06, in the same order, and `maintain(budget)` calls the dead
  hand (`maintainEviction()`). `DbStarter.java`'s diff is a count of
  the nodes taken (028-89).
* For Java: (script, report) EvictionInvariance and the conformance
  set `evict` in `level4.sh`, LEVEL 4 OK on 2026-11-30.

**P10. 3.1: the abstract model in `lean/` ("records, startup from the
stream's tail, eviction with handles, reclaim's cut"), and the counts:
209 files, about 68,000 lines, 254 theorems; 3.2: 144 files pinned.**
Holds as stated.

* Counted at `d2cdada7`: 209 files of `lean/contract/` and 67,701
  lines; 254 `#print axioms` lines in `Axioms.lean` (six replaced by
  six since the tag, in reclaim's values); 144 files in
  `statements.pin`. The gate was not run here.

**P11. Section 4, "The platform": "The model assumes that a synced
append is durable, that a crash leaves at most a torn tail (a partly
written last record), and that bytes read back are the bytes
written."** Holds as stated.

* It is what the model assumes (section 2.1).

**P12. Section 4: "Covered by the crash, power-loss and kill tests
(section 5, items 2, 3, 5)."** Not covered since 035-01 and 035-02
(2026-11-26), for the second assumption.

* A crash is known to leave other things than a torn tail (K1.1), and
  the tests named do not test that assumption in the environment
  (K3.1, K3.2).

**P13. Section 4: a synced append is durable through a crash of the
process, of the operating system or a power loss with hard sync, the
default.** Holds as stated.

* (code) `FileStream(File dir)` forces each append
  (`FileChannel.force(true)`) before it returns; "Hard sync, the
  default" in its Javadoc.
* New since the tag, and not in the text (K2.5): a cut's deletes are a
  batch with one force of the directory, so a power loss can leave a
  gap in the files, which the open takes as the stream's new front
  (028-66). Durability then rests on one more rule: a file is deleted
  only after the cut's record is forced (`forceTo()` before each
  batch; `Reclaim.cutIfDurable`). (item) 028-66, 5.4. Tested: P21.
* After a force that fails: cannot tell (P15).

**P14. Section 4: with per-append forcing off, durable through a crash
of the process only; a hole that recovery does not handle; the
power-loss tests are a model, not a power cycle.** Holds as stated.

* (code) `FileStream(File dir, boolean forceAppends)`. (report)
  level 3: "of 96 hole images 0 recovered, 96 failed (a known limit,
  bergdb 014-01)".

**P15. Section 5, item 2, after a force that fails.** Cannot tell.

* (item) 035-06, section 3.3, from Rebello et al. and the code, not
  run: on ext4 and xfs, after a failed force and a restart of the
  process without a restart of the machine, a start reads the failed
  append's records from the page cache, takes them, appends after
  them, and its syncs return, while the blocks are not on the disk.
  Its status: "Not handled; not tested".
* What holds, tested: a failed force is not acknowledged and fails
  the database (`FileStreamPowerLossTester.testFailedForce()`,
  `StorageFaultTester`; (item) 035-06, 3.1).
* What would tell: a test with a fault below the file system (035-06,
  3.10), or a stated limit: the storage must not report a failed
  force (K2.6).

**P16. Section 4: "Damaged bytes are detected on a best-effort basis
only."** Holds as stated.

* (code) `AppendOnlyStream`, "CRASHES": "its checksums and checks find
  some damage of the stored bytes, not all". More is found since
  028-67 (a meta block's place and ID, a record header's check).
* It is not a limit for K1.1 and K1.2: their bytes come from a kill
  of the process on a sound storage, with hard sync.

**P17. Section 5, introduction: the level scripts in full in
`night.sh`; `week.sh` with more kills.** Holds as stated.

* (script) `night.sh`, `week.sh`. (report) NIGHT OK, 188 minutes, on
  `f736274b`; WEEK OK, 343 minutes, on `d6d7ad69`. From `f736274b` to
  `d2cdada7`, `java/src/bergdb/storage`, `stream`, `DbStarter.java`,
  `Eviction.java` and `lean/` differ by one line of
  `FileStream.java` (`git diff --stat`).

**P18. Section 5, item 2: CrashTest (`level2.sh` to `level4.sh`),
PowerLossTest (`level3.sh`, each seed with forcing on and off),
`kill-restart.sh` (`night.sh`: 1,000 kills; `week.sh`: 3,000 more).**
Holds as stated.

* (script) CrashTest: `level2.sh` step 5, `level3.sh` step 4,
  `level4.sh` step 3. PowerLossTest: `level3.sh` step 7, 8 seeds,
  1,500 transactions. `night.sh`: `stress/kill-restart.sh 1000`.
  `week.sh`: `kill_seeds 1000` on two seeds and on a third with the
  commit check.
* (report) night: "POWERLOSS OK: 8 seeds, 488 cold recoveries; without
  per-append forces 496"; "KILL RESTART OK: 1000 kills and 49 exits".
  week: kill-restart-week and kill-restart-cc ok, 1,000 kills a seed.

**P19. Section 5, item 3: "A crash leaves at most a torn tail. The
same tests."** Not covered since 035-01 and 035-02 (2026-11-26).

* The assumption is known not to hold on APFS after a kill of the
  process (K1.1). The same tests run (P18), but two of them make the
  torn tail themselves and the third runs on one machine (K3.1,
  K3.2).
* Missing: the assumption restated as what a start handles and what
  it refuses, with the tests of P20 named, and the limit of K1.1.

**P20. The start's new paths are tested, by tests that 030-26 does not
name.** (Not a sentence of 030-26; listed for P19 and K2.2.)

* (code, script) Unit tests, in `before-commit.sh`:
  `FileStream.testZeroTailRemoved`, `testZeroTailLastFileOnly`,
  `testZeroTailCutAtFirstAppend`, `testZeroTailFileSize`,
  `testZeroTailCutBeforeFirstAppend`;
  `DbTesterStream.testRefusedStartsKeepZeroTail`; `DbTesterTail`'s
  `testStaleTailsSample`, `testS1Refused`,
  `testTornRecordHeaderChecked`, `testCompletionTakenLater`,
  `testCompletionTakenLaterFiles`, `testOtherBlocksPassedOver`,
  `testRefusalsAfterTheWalkWriteNothing`,
  `testOtherFormatRefusedFilesUnchanged`. F-tests, in
  `before-commit.sh`: `DbTesterStream.testZeroedTailOverMetaBlock`,
  `DbTesterTail.testStaleTailsFull`, `testStaleTailFiles`. Night
  tests, in `night.sh`: `DbTesterTail`'s `Full` forms and
  `testLongZeroRunInHeader`.
* (item) 028-60, section 9: the two kept files of real kills (seeds
  63 and 91) start with every synced transaction, by hand, outside
  the repository. 028-67: CorruptStreamTester's full set, by hand.

**P21. The gap is tested** (for P13; not a sentence of 030-26).

* (code, script) `FileStreamPowerLossTester`'s images `subset_delete`
  and `gap_delete` in every trace of PowerLossTest (`level3.sh`, step
  7); unit tests `testRecoveryAfterEverySubsetOfABatch`,
  `testStartRefusesAStreamThatLacksBytes`,
  `testStartDeletesTheDatabasesFileBeforeAGap` (`before-commit.sh`).
* (item) 028-66, 6.7, R1: the trace requires a CLOSE force only if a
  stream file has unforced bytes when `close()` begins.
  `flush-order.sh`, whose validator 028-66 changed, is run by hand
  only (K3.3).

**P22. Section 5, item 5: RestartStress (`level1.sh`, `level2.sh`),
RestartInvariance (`level1.sh` to `level4.sh`), `kill-restart.sh`;
"Damaged bytes: best effort only."** Holds as stated.

* (script) RestartStress: `level1.sh` step 4, `level2.sh` steps 2 and
  3. RestartInvariance: `level1.sh` step 5, `level2.sh` step 4,
  `level3.sh` step 3, `level4.sh` step 3. (report) all four levels ok.
* One case is known where bytes that were not written pass every
  check (K1.2).

**P23. Section 5, item 9: "RestartInvariance, EvictionInvariance, and
`conformance.sh`'s runs B and E: `level2.sh` to `level4.sh`".** Holds,
the text is stale.

* (script) EvictionInvariance runs in `level4.sh` only (step 2).
  `conformance.sh`'s sets: `small` and `drain` in `level2.sh`,
  `reclaim` and `crash` in `level3.sh`, `evict` (run E) in
  `level4.sh`. All in `night.sh`, so what runs each night is as the
  text means (K2.8).

**P24. Section 5, item 13: Java's startup builds what the stream
holds.** Holds as stated.

* (script) `conformance.sh` in `level2.sh` to `level4.sh`;
  ReclaimReaders "on a cold cache" in `level3.sh` step 5, and in
  `level4.sh` step 4; the probes after restarts from the cut stream
  in `conformance.sh reclaim`, `level3.sh` step 8. (report) ok.
* These checks start from streams that a run or a clean cut left.
  That a start takes the right bytes as the stream after a kill is
  P20's and P21's.

**P25. Section 5, item 4, in part: the eviction readers' tests
(`level4.sh`), InterruptStress (`level3.sh`).** Holds as stated.

* (script) `level4.sh` step 1 runs `EvictionReaderTester`, unit and
  f; `level3.sh` step 9 runs InterruptStress, 60 s. (code) Since
  028-90 (`8f3a5510`, 2026-11-29) InterruptStress has a worker that
  calls `maintain(budget)`. The storage's forces are not interruptible
  and force again on a new channel after a
  `ClosedByInterruptException` (`DbFile.force()`,
  `FileStream.forceDirectory()`), as at the tag; new since the tag is
  `readLeftover()` (028-66), which reads again in the same way.

**P26. Section 6 and the page's head: "Kept up to date with `main`
... a change to a proof, to the tested assumptions or to the checks
that cover them updates this page in the same change"; "This page
states the claim as of 2026-11-23".** Holds, the text is stale.

* 030-26's last change is of 2026-11-24 (`git log`). Since then
  028-60, 028-66, 028-67, 028-70, 028-79 to 028-81, 028-88 and 028-90
  changed what a crash leaves that a start handles, and the checks,
  and none updated the page (K2.1).

**P27. Section 1: "The claim is for the code on `main` since
2026-11-19 (record format 8)."** Holds, the text is stale.

* (code) `StoredTrans.RECORD_FORMAT` is 9 (031-06; 028-67, the header
  check); the meta block's version is 156 (`MetaBlock.VERSION_156`).
  `main` refuses a database of release 2026.6 at its first block
  (`RecoverableStream.versionRefused()`). K2.9; the writer's side of
  it is another part of 030-41.

## 3.2 030-38

030-38 is a record of release 2026.6, done on 2026-11-24. The verdicts
are for `main`; where release 2026.6 itself differs, it is said.

**P28. G3. After a crash, the database is as it was after the last
whole record.** Holds as stated.

* "If the stream keeps the records of the first k transactions whole
  and nothing after them" is the model's crash relation. (Lean)
  `pe_full`, `full_recovery`, `crash_java_reads`, `lazy_java_reads`
  (with `OpsOK`, `SIS/Phys.lean`), `pe_crash_reads`: all there,
  unchanged, in `Axioms.lean`. "What a crash leaves in the storage is
  G12": so G3 does not carry K1.1; G12 does.

**P29. G4. Restarts change nothing.** Holds as stated.

* As P7.

**P30. G5. Eviction changes nothing.** Holds as stated.

* (Lean) `full_eviction`, `evict_java_reads`, `handles_java_reads`
  (`Contract/RecoverCutTheorems.lean`; `Axioms.lean`, line 116). As
  P9.

**P31. G12, first part: with hard sync, a transaction whose record
was synced survives a crash of the process, a crash of the operating
system or a power loss.** Holds as stated.

* As P3 and P13; after a failed force, P15.

**P32. G12, second part: "what a crash leaves after the last whole
record is a partly written record at most, which a start leaves
out."** Not covered since 035-01 and 035-02; for release 2026.6
itself, not true on APFS.

* `main`: zeros of at most 8 MB are left out, so the outcome holds
  for them; a deleted file's bytes are refused, so it does not
  (K1.1).
* Release 2026.6: (item) 028-60, "What", and 033, RB-012 (S2,
  releases 2026.5 and 2026.6): after a kill on macOS, zeros over a
  meta block's position, or past a record's end, stop the start
  until a person cuts the file.

**P33. G12, the rest: forcing off, and the tests (CrashTest,
PowerLossTest, `kill-restart.sh`).** Holds as stated.

* As P14 and P18.

**P34. G13. A value read back has the bytes that were put: the
tests.** Holds as stated.

* (script) As P22; the unit tests and the f-tests in
  `before-commit.sh` (`bergdb.dev.Unit`, `bergdb.dev.F`);
  `stress/apps.sh` in `week.sh` (apps-quick, apps-soak-cc,
  apps-kill-cc; (report) ok). K1.2 is a case for its limit.

**P35. G14, in part: the eviction readers' tests, InterruptStress.**
Holds as stated.

* As P25.

**P36. Section 3, links 9 and 13.** Link 13 holds as stated; link 9
holds, the text is as stale as item 9's (P23).

**P37. Section 4, item 12: durability and the storage's forcing.**
Holds as stated.

* As P13 and P14.

## 3.3 The counts

Of the 35 claims (P1 to P37 without P20 and P21, which are not
sentences of the two pages):

* holds as stated: 24 (P1, P3, P6 to P11, P13, P14, P16 to P18, P22,
  P24, P25, P28 to P31, P33 to P35, P37);
* holds, the text is stale: 6 (P4, P5, P23, P26, P27, P36);
* not covered since a change or a finding: 4 (P2, P12, P19, P32);
* cannot tell: 1 (P15).


# 4. The changes, one by one

For each change the task names: whether the model still describes
what Java does, and where the pages stand.

* **028-60, a tail of zeros** (part 1 `9cbf47f6`, 2026-11-25; part 2
  `ac33aa93`, 2026-11-27). The model is untouched and still fits: the
  cut gives a prefix (section 2.3). The pages say "at most a torn
  tail", which the environment does not give (K1.1); the tests are
  P20's.
* **028-66, option C** (`e848c58f`, `34d1a10f`, `05087002`,
  2026-11-27). The stream is the bytes from the file after the last
  gap to the end; reclaim's cut decides what of it a start reads. The
  model fits, given the rule of P13. The pages do not mention a gap
  (K2.5). The review's R1 to R5 are fixed (item, 6.7), R1 in the
  tester, R2 to R5 in the product.
* **028-67, C1 and C3** (`b0aac3a9`, `53ff486f`, `b7f21db4`). A start
  can refuse where the pages say it leaves a torn record out (K1.1);
  one stale tail passes the checks (K1.2). C2, a cut of such a tail,
  is held for 028-77.
* **028-70** (`2b134c37`). A refused start writes nothing. No claim
  of the pages depends on it; none says it.
* **028-79, 028-80, 028-81, 028-88** (2026-11-28): other bytes at a
  meta block's position, a creation's zeros, the ID in `created.txt`,
  `created.txt` written by a rename and forced. Refusals and their
  messages; see K2.3 and K2.7.
* **028-83, 028-90** (interrupts). The storage's forces and reads are
  made again after an interrupt closes a channel; InterruptStress
  covers `maintain(budget)` since 028-90 (P25).
* **The node size and the database ID in the meta block.** The node
  size was there at the tag (005-50). The ID is compared since 028-67
  (each block) and 028-81 (`created.txt`). Neither is in the model; a
  mismatch is a refusal.
* **Eviction and the cache.** No change of mechanism (P9).
* **035-01** (zeros on APFS): K1.1. **035-02** (a deleted file's
  bytes): K1.1, K1.2. **035-04, section 3**: the prefix that 014-01,
  section 7, requires is what BOB found on the default modes of ext3
  and ext4, on btrfs and on xfs, and not on six other Linux
  configurations (3.1, 3.2); "APFS and HFS+ after a power loss are not
  measured anywhere" (3.2): K2.6. **035-06** (a failed force): P15.
  **035-07, section 4**: the start's reading of the tail, as section
  2.2 here; its "what it cannot tell apart" (a crash's tail from
  forced bytes lost at the end) is the limit that the Pub API's guide
  states ("The files") and 030-26 does not: K2.6.


# 5. Findings

## K1. A claim no longer true, or an assumption that does not hold

**K1.1. "A crash leaves at most a torn tail" does not hold on APFS,
and in one of the two known cases the database then does not start.**

* Where: 030-26, section 1 (P2), section 4 "The platform" (P12),
  section 5, item 3 (P19); 030-38, G12 (P32).
* Zeros. (item) 035-01, sections 6, 7 and 9: on APFS a kill of the
  process during a write of more than one page can leave zeros within
  the last file's length, from a page boundary on: 35 files in 21,200
  kills on F53's internal SSD, with hard sync more often than a
  prefix; three times in about 9,500 kills of BergDB's writer
  (031-02, F1). Linux (ext4, s1) and HFS+ left prefixes or nothing.
  `main` leaves such a run out, up to 8 MB, so the outcome that the
  pages promise holds for it; release 2026.6 refuses such files
  (RB-012).
* A deleted file's bytes. (item) 035-02, sections 7 and 9: on an APFS
  RAM disk and an APFS disk image, 6 of 7 and 4 of 4 cut first writes
  of a new file held a deleted file's bytes within the length; on
  F53's internal SSD none in 63, where such blocks read as zeros (a
  hypothesis: TRIM; an external disk without it is not measured).
  (code) `main` refuses such a tail with a `BadTailException`, having
  written nothing; a person cuts the stream at P. A run of zeros of
  more than 8 MB that reaches past a record's end is refused the same
  way.
* So on `main`: after a kill of the process, with hard sync, on a
  sound storage, a database can refuse to start. By the measurements
  the wrong bytes are in the write that the kill cut, so no
  transaction that a sync returned for is lost; the database is not
  available until the cut. The pages state no such limit, and section
  4 says the kill tests cover the assumption.
* Proposed:
  * 030-26, section 4, "The platform": replace "a crash leaves at
    most a torn tail" as the thing covered by: what a start does with
    each tail it knows. A cut record is completed as an aborted one.
    Zeros of at most 8 MB at the end of the last file are left out.
    Any other tail is refused before the start writes, with the
    position to cut at. Name the environments where each was seen
    (035-01, 035-02), and say that the storage's fault model is under
    review (035-03).
  * 030-26, section 1: after "whose record the storage kept whole",
    add the condition: if the start takes the tail; a tail that is
    not the stream's own records is refused, and the database starts
    after a person's cut (section 4).
  * 030-26, section 5, item 3: restate as "what a crash leaves at the
    stream's end is one of the tails a start handles or refuses",
    with P20's tests and their scripts, and the kills as the test of
    the environment on one machine.
  * 030-38: a dated note under G12, as the page is a record of
    release 2026.6: RB-012, and that 2026.7's list restates G12.
  * No new 028 entry: 028-67's C2 and 028-77 hold the decision.

**K1.2. A stale tail can pass every check: a record whose header is
its own and whose later nodes are another file's.**

* Where: 030-38, G1's "A crash never shows a part of a transaction
  (G3, G12)" and G13; 030-26, section 5, item 5.
* (item) 028-67, "Found, not covered by C3 as decided": the header's
  check ties the header to its place and database; a node's checksum
  covers the node's bytes, not its place. With two databases of the
  same record layout, the last file held the other database's bytes
  from inside a record, after its header. The start refused at the
  record after it; the stream cut at P, as the refusal's message
  says to cut it, held the other database's value of one key.
  035-02, section 12, before C3, listed wrong data from a deleted
  file whose records parse at their new place as not settled; C3
  closes it for a record's header, not for its nodes.
* (code) `walkTail()` parses the last committed record whole
  (`recordProblem()`); if it parses, the start takes it. Nothing read
  here rules out such a record as the stream's last, taken with no
  refusal; no test makes that case.
* It needs APFS on a device that keeps a deleted file's blocks, a kill
  during an append, and a deleted file with the same layout at the
  same offsets. Decided (Frans, 2026-11-28): the nodes' place goes
  with 028-77's review, not in 2026.7.
* Proposed: a limit in 030-26, section 4, beside "Damaged bytes": on
  such a storage a kill can leave another file's bytes that pass the
  checks, a record or a value that was never committed; with 028-67's
  section as the evidence. No new entry (028-77, 035-03).

## K2. True in substance, the text stale

**K2.1. 030-26 was not updated with the changes of 2026-11-25 to
2026-11-29** (P26). Its rule, "updates this page in the same change",
was not followed by 028-60, 028-66, 028-67, 028-70, 028-79 to 028-81,
028-88 or 028-90; the page says "as of 2026-11-23". Proposed: after
the edits below, the date of the claim and a log entry; and 030's
rule "030-26 stays true" named in 028's entry template or in 034-02,
so that a change to the storage's checks asks for it.

**K2.2. The tests of the start's new paths are not in section 5**
(P20, P21). Proposed: name them in items 2 and 3 with their scripts:
`DbTesterTail`, `FileStream`'s zero-tail tests,
`DbTesterStream.testZeroedTailOverMetaBlock` (`before-commit.sh`; the
`Full` forms in `night.sh`), and the power-loss tester's images with
a gap (`level3.sh`).

**K2.3. "BergDB's only durable storage, appended to and never
changed"** (P4). Proposed: "the stream as BergDB reads it is only
appended to", with the one rewrite, the cut of a tail of zeros at the
first append after a start (028-60), and `created.txt` named as a
second file that a start reads (the database ID; 028-81, 028-88).
Whether a start may rewrite the tail at all is 028-77's.

**K2.4. 2.3 does not say what a start decides before it reads** (P5).
Proposed: two sentences in 2.3: the theorems begin where Java has
taken a prefix of whole records as the stream; which bytes those are,
and that a start may refuse, is section 4's and tested.

**K2.5. Durability rests on one more rule since 028-66** (P13).
Proposed: in section 4, "The platform": a cut deletes its files in a
batch with one force of the directory; a power loss can leave a gap,
taken at the next open as the stream's front; safe because a file is
deleted only after the cut's record is forced; tested by the
power-loss model's images with a gap.

**K2.6. The environment is not named, and three limits of the
storage are not stated** (P15; section 4 above). Proposed, in section
4, "The platform":

* the kills and every other test run on one machine, F53: macOS, APFS,
  the internal SSD ((report) "on f53"); Linux was probed outside the
  scripts (035-01, section 8);
* a start cannot tell a crash's cut tail from forced bytes lost at
  the end, a shorter or missing last file or zeros in place of forced
  bytes: it starts without them (the Pub API's guide, "The files";
  035-07, 4.7); the 8 MB bound limits the zeros taken so;
* the prefix is what common file systems' default modes give, not all
  (035-04, 3.1 to 3.3);
* after a force that the storage reports as failed, durability is not
  tested (035-06, 3.3).

**K2.7. A crash during the creation of a database** (section 2.3).
The start refuses it (`DatabaseNotCreatedException`: remove the files
and start again); the model's crash keeps at least the first record.
No user transaction can have returned before the creation ends, so
nothing is lost. As at the tag. Proposed: one sentence in 2.3 or
section 4.

**K2.8. Item 9's scripts** (P23). Proposed: "RestartInvariance
(`level1.sh` to `level4.sh`), EvictionInvariance (`level4.sh`),
`conformance.sh`'s run B (`level2.sh`, `level3.sh`) and run E
(`level4.sh`)", after a check of which sets have run B.

**K2.9. "Record format 8"** (P27). Proposed: "record format 8 in
release 2026.6; 9 on `main` since 2026-11-27 (031-06, 028-67), with
meta block version 156"; with the writer's part of 030-41.

## K3. A check that does not run as stated or reach the new code

No named check fails to run where the text says. Two do not reach
what item 3 names them for (K3.1, K3.2), and two checks are not in a
script (K3.3, K3.4):

* **K3.1. CrashTest and PowerLossTest make the torn tail themselves.**
  (code) CrashTest cuts a copy of the stream at chosen positions;
  the power-loss model keeps the forced bytes and "an arbitrary
  prefix of the unforced tail" (`FileStreamPowerLossTester.ModelIo`),
  and makes holes only with forcing off. Neither makes zeros within
  the length or another file's bytes. They test recovery from the
  assumed tail, not item 3's assumption.
* **K3.2. `kill-restart.sh` tests the environment on one machine, and
  does not say what it met.** (script, code) Real kills of a JVM on
  F53. It reaches the zero-tail cut only when a kill happens to leave
  zeros (three in about 9,500 kills of another harness, 031-02), and
  prints nothing then: outside `FileStream`, only `DbTesterStream`
  calls `getZeroTailRemoved()`. A deleted file's bytes were not seen
  on the internal SSD (035-02, section 6), so its kills are not
  expected to meet the refusal of K1.1.
* **K3.3. `flush-order.sh` is run by hand only.** (script) No script
  calls it. 028-66 changed its validator and ran it (item, 5.7, 6.4).
* **K3.4. A failed force followed by a restart is not tested** (P15).
* Proposed: `kill-restart.sh` counts and prints the starts that left
  a tail of zeros out (a line of the report; a 028 entry); a decision
  whether `flush-order.sh` joins `week.sh` or the release checklist
  (034-02); kills on a second environment (Linux, and an APFS volume
  that keeps deleted blocks) as a task of 035, where 035-01's and
  035-02's probes are.


# 6. What was not checked

* Nothing was built or run: no gate, no level script, no kill. That
  the theorems still build is the gate run's.
* Reclaim's cut theorems, RC1 and RC4, and how 031-06 (one record an
  action, `maintain(budget)`) meets the model of the steps: another
  part of 030-41. Section 2.3's line on a gap leans on them.
* The writer, the reads and the dirty-node bound: other parts.
* The Java code was read at `recover()`, `walkTail()`,
  `Db.startInner()`, `refuseIncompleteCreation()`, `DbFile.force()`
  and `FileStream`'s and `RecoverableStream`'s Javadoc; not line by
  line: `foreignBlock()`, `tornRecordIsOwn()`,
  `fixLastTransactionIfNeeded()`, `checkLeftovers()`,
  `zeroTailLength()`, `runCuts()`, `Reclaim.initFromDb()`,
  `StoredTrans`'s parse and header check, `BufferedStream`,
  `StorageManager`, `Util.writeFileDurably()`. What is said of them
  is from their Javadoc and the items.
* The tests were found by name and group and placed in their scripts;
  their bodies were not read, but for the headers of CrashTest,
  PowerLossTest, `kill-restart.sh`, `conformance.sh` and the level
  scripts.
* The 25 commits of `java/` after the night's commit (`f736274b`)
  were taken by their messages (Javadoc, one test, two apps), and by
  the one-line diff of `FileStream.java`.
* 035-03, 035-05, 035-08, 035-09 and 035-10 were not read; of 035-04,
  sections 3.1 to 3.3 and the status lines of 3.4 to 3.12; of 035-06,
  sections 3.1 to 3.3 and 3.7; of 035-07, section 4; of 028-66,
  sections 5.5 and 6.1 to 6.3, 6.6 and 6.7, not its review; of
  028-83 and 028-90, the openings.
* 027-11, 027-13, 027-14 and 027-03, the maintained descriptions of
  the start and the storage, were not compared with the code.
* The C clone and Android.
