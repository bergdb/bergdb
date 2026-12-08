# 006-39 Day work, 7 December 2026

Created 2026-12-07 by Frans Lundberg. Status: open. The plan for the
lead's day of 2026-12-07 (lead-1207), a Monday: the plan, the
decisions, the progress and the outcome. The way of working is
013-04's (the lead).


## 1. The request

* lead-1207 started at 10:50, after the pause of the work on BergDB
  since 2026-12-01 (006-38's Outcome). Nothing ran in between; `main`
  at `016770ff`, clean, the code `f503eaeb`'s: `NIGHT OK`, no known
  bug.
* The week's usage was 7 % at 10:50 and resets at 22:00. Frans wants
  the remaining allowance used, by work that runs unattended.
* The plan below was prepared with Frans in the session bergdb-db,
  sent to the lead at 10:57 and approved by Frans at 11:03.
* Open from 006-38 (its section 4), besides 035-10's decisions: Frans's
  word on the restated statement of 2026-11-27 and the draft of 030-26
  (the local branch `028-97-030-26-current`); the Javadoc's three
  wordings.


## 2. The plan

Until the week's reset at 22:00, in order of priority.

1. **035-10, stage 1**, on local branches that are not pushed; no code
   lands on `main` without Frans's word.
   * **The design first, 035-11**, before the code: the algorithm of
     `FileStream`'s open with generations (035-10, sections 3.7 and 9),
     exact, and checked by an executable model that enumerates, for
     small sizes, the appends, cuts, front cuts and crashes with every
     subset of a cut's deletes; the anchor's rule after a cut of the
     front (section 3.6, point 1); the creation's rules restated
     without the last byte (section 3.6, point 6); and the build plan:
     packages for steps 3 to 6 and 9 that agents build in parallel in
     separate clones, with the interfaces between them stated exactly
     (`cutTail`, record format 10, the write buffer, what a start
     reports). Then step 1's texts on the same branch.
   * **Step 2, the tail's model**, in parallel: `cutTail` in the
     provider's interface as section 3.3 states it, the test provider
     for `MemoryStream` and, through `FileStreamIo`, for `FileStream`;
     the part with generations takes 035-11's algorithm. Its tests
     that fail on today's code by design have a runner of their own
     and stay out of `before-commit.sh`.
   * **Steps 3 to 5** from 035-11's packages, when the design is
     reported: the provider (`cutTail`, `FileStream`'s names, open and
     new file at a cut), the storage layer's write path, record format
     10 and the new start.
   * **So that a later change to units marked in the stream stays
     small**, the rule for what is whole at the stream's end is in one
     place in the storage layer. What carries over to marked units: the
     provider's contract, `cutTail`, the new file at a cut, the start
     that drops a tail and appends nothing, the tail test storage, W,
     the cut's report, forcing always on. What would be made again: the
     record's check, the tests' "prefix of records", and the timed
     sync, which stage 1 keeps where it is.
   * **The aim by 21:30**: the contracts' texts; step 2's test storage;
     the provider with `cutTail` and `FileStream`'s new file at a cut;
     record format 10 with the new start working on the branch; the old
     crash tests (`DbTesterTail`, `CorruptStreamTester`,
     `FileStreamPowerLossTester`) restated in part. Not today: the
     review, `night.sh`, `week.sh` and `timing.sh` on stage 1. Stage 1
     with its gates is about a week (035-10, section 8).
   * **The record** of the build is 035-12: one file a step, the
     branches, what is done and what is left.
2. **`week.sh` on `main`**, started after 22:00, so that it does not
   take the machine from the day's work. Not run since 028-89 landed;
   the last was on `d6d7ad69` (2026-11-29).
3. **The C clone to release 2026.6.**
   * A new local repository, bergdb-c, with the history of
     `items/022-bergdb-c/c/`. Its name on GitHub, whether it is public,
     and its licence are Frans's and are open; nothing is created on
     GitHub. 022 stays the port of 2026.4.
   * The Core in C brought to release 2026.6 (record formats 7 and 8:
     the merges at the delete with CRC-32C, the PE writer), not to
     `main`.
   * The Pub layer in C as a study only: a proposed C API for objects,
     indexes and `rw()` actions, and a plan with sizes.
   * Planned first: one agent creates the repository, writes the plan
     of the port in packages and the outline of the study; the port's
     agents work from that plan.
4. **Todo entries that need no decision**: 036-01, then 028-98's items
   5 and 8.


## 3. Decisions

Frans, 2026-12-07:

* The plan of section 2 (11:03).
* **035-10: stage 1 is built**, with the proposal's choice in each of
  its decisions 1 to 8 (035-10, section 10), on a branch. Decision 1,
  the atom in the bytes, is seen again after stage 1: a unit marked in
  the stream (035-10, section 11) is left open. Decision 4 replaces N1
  of 2026-11-28 (031-07) with N4, the record's check as record format
  10 (11:03; recorded in 035-10).
* The weekly limit is 99 % until the week's reset at 22:00 (11:03).
* Fable agents whenever the lead chooses, today (11:03).
* `week.sh` runs after 22:00 (11:03).
* The C clone is part of the day, and is planned first by a Fable
  agent at high effort (11:04).
* The number of agents is the lead's to decide today: ten or twenty
  if that suits the work and the usage allows it (11:09). 013-04's
  rule is four.

The lead:

* No new agent work after 21:30; the agents stop at 21:15 with their
  State notes; the summary goes to `news.md`.
* New numbers: 035-11, stage 1's design, written on the branch
  `035-s1-design`; 035-12, stage 1's build record, the directory
  `12-stage-1-build/`; 036-02, a todo entry from 035-10's section 12
  ("Not checked"): whether a failed read can still let the write
  buffer be flushed at a close. The entry and its row in 036's
  readme come with its branch.
* The study of the Pub layer in C starts beside the C clone's plan,
  as it writes one document and no code; the inventory for stage 1's
  step 6 starts beside the design, as it reads today's tests only.
* 035-11's first part is due at 13:15 and the C clone's plan at 12:45;
  the agents of steps 3 to 5 and of the port start from them.
* The later sizes of the day follow the usage: the status line's
  figure at each check-in, and the Fable figure beside it. Stage 1
  has the first claim on the allowance; the C port's agents run on
  Opus (11:35).
* 036-02: until Frans chooses, option A is built on stage 1's branch
  as a part of 035-10's step 4, which changes the same classes;
  nothing of it on `main` (11:35).
* The meta block's version becomes 157 on stage 1's branch, so that
  an older stream is refused at its first block by every provider
  (035-11, section 6.2; 11:55, after the review of the design). Frans
  sees it at the landing.
* `cutTail` stays a default method of `AppendOnlyStream` for now;
  whether it becomes abstract is settled when stage 1 is whole
  (035-11, section 6.1).
* The week of the Fable models is the scarce allowance, not the week
  as a whole: 37 % against 23 % at 12:15, and the lead runs on it. No
  new Fable agent since 12:17; the work goes on with Opus at xhigh.
* One Fable agent again at 15:25, for the review of stage 1 as a
  whole: the week was at 36 % and the Fable week at 47 %, with six and
  a half hours left.
* **The bound of the tail is W plus the header's span** (16:15, after
  the review of the whole; built in `d1f20020`): a start refuses a
  tail only where it is at least W plus the span of the header at P
  (32 bytes; 160 where a block lies among them) and the header at P
  does not hold its check for a record that reaches past the tail.
  035-10's section 3.6, point 4, stated W. The reason: the write
  buffer may hand the provider the first bytes of a large record
  alone, fewer than its header; a power loss in the next append, of at
  most W, then leaves a tail of up to W plus the span with no header
  that checks, and the bound W refused that sound database at every
  start. The rule is changed in the start and not in the buffer, where
  "no part before the header is in" could make a writer wait for ever
  on a small buffer. Frans's to overturn.
* **The two appends where the joined array cannot be allocated are
  kept** (16:55; a review proposed that the flush fail instead). The
  reason: a shortage of memory should not fail the storage; the start
  needs only that the appends of one flush are together at most W and
  that the durable length moves after the last of them, and a crash
  between the two leaves a tail within W that the start cuts. The
  rule's words and a test with an injected allocation failure state it
  (`2f9ea996`).
* **Every exception of the provider's `cutTail` fails the write buffer
  and the storage for good**, the three refusals that the interface
  names as leaving the stream as it was too, and is thrown as it is
  (17:55; `61f5441e`). The reason: only a start cuts, and a start that
  gets any exception from the cut fails and closes, so a refusal that
  leaves the buffer usable serves nobody, while a provider that throws
  one after it made the cut would leave lengths reported durable that
  are not.
* 036-02's option A is on stage 1's branch as one merge (`14d532b7`):
  reverting that merge takes it out if Frans chooses B or C.
* The five Pub tests that assert the refusal of other bytes at
  position 0 follow the branch's behaviour in a commit of their own
  (`da99ac6d`), to be reverted if Frans keeps today's refusal (035-11,
  section 8, point 1).
* The stage 1 branch is in this repository as the local branch
  `035-stage1`, not pushed (18:23), so that it does not live only in
  the day's work directory.
* `night.sh` starts with `week.sh` after 22:00, as code landed on
  `main` today (028-98's items 5 and 8).

The C clone's plan (bergdb-c, `plan/01-port-2026-6.md`, section 3), by
rules that stand, Frans's to overturn:

* `TransCheck` is not ported.
* The C API follows `Db`: the `startup_distance` option goes, and
  `max_node_size` becomes a setting for tests.


## 4. Progress

* 10:50 lead-1207 started: the state directory, the watchdog, the
  check-in job. No earlier lead was open.
* 10:57 The plan arrived from the session bergdb-db; the lead read
  035-10's sections 8 to 12.
* 11:03 Frans approved the plan; the limit set to 99 %.
* 11:05 Four agents started, each in its own clone:
  * s1-design (Fable high): 035-11, branch `035-s1-design`; its first
    part by 13:15, then step 1's texts;
  * s1-tail (Fable high): 035-10's step 2, branch
    `035-s1-tail-model`; its record is 035-12's `step-2.md`;
  * c-plan (Fable high): the repository bergdb-c, the plan of the port
    and the outline of the study; by 12:45;
  * todo (Opus high): 036-01 on the branch `036-01`, then 028-98's
    items 5 and 8 on `028-98-5-8`; until 17:00.
* 11:05 A one-off job at 22:05 starts `week.sh` on `main`.
* 11:09 006-39 made (`9db16714`); 035-10's decision recorded, with
  notes in 031-07, 028-67, 028-77 and 028-78; 035-11 and 035-12
  registered.
* 11:12 Three more agents started, each in its own clone:
  * c-pub (Fable high): the study of the Pub layer in C, one
    document, no code; until 16:00;
  * s1-tests (Opus xhigh): the inventory for stage 1's step 6, each
    old crash and recovery test with its fate, and a split into
    packages, in 035-12's `step-6-inventory.md`; branch
    `035-s1-tests-inventory`; until 14:30;
  * flush (Opus xhigh): 036-02, with a fix if it is a fault; branch
    `036-02`; until 15:00.
* 11:26 c-plan reported:
  * the repository bergdb-c is made, 44 commits: the 42 of
    `items/022-bergdb-c/c/`, a setup commit and the plans; its gate
    from the new place: `C BEFORE COMMIT OK (326 s)`, against release
    2026.4;
  * the plan is `plan/01-port-2026-6.md` there: the packages A (the
    harness and the stored formats), B1 (the PE writer), B2 (the Dag
    around the writer), C (Db, Trans and the API), D (reclaim) and E
    (the cross tests, the full gate, the readme), landed on an
    integration branch `port-2026.6`; bergdb-c's `main` stays the port
    of 2026.4 until the full gate passes on the branch;
  * the diff from 2026.4 to 2026.6, verified: +8,044 and −2,897 lines
    in 48 non-test files of the Core; for C about 5,000 lines written
    or changed, 2,150 deleted and 2,500 of tests;
  * `pubimp` outside tests is 11,619 lines in 26 files at the tag, not
    about 23,000; the outline of the study uses that figure;
  * its estimate for 21:15: A, B2's first two landings and C landed
    with their unit gates, and C reading Java's 2026.6 streams, likely;
    `pe.c` passing Java's vectors likely or close; the first whole
    streams equal to Java's possible, not promised;
  * not today: reclaim's byte equality, the full gate, the writer's
    short way, the long runs, the report: about one more day of agents
    and half a day of runs, if the writer's bytes come out equal
    without a long search.
* 11:27 flush reported, 036-02 (branch `036-02`, items only, no Java
  changed):
  * a failed read that the stream does not record as its own failure
    writes the write buffer at once, before the failing call returns;
    with `FileStream`'s own I/O errors, and after a failed append,
    flush or force, nothing more is written;
  * no written contract says what a failed read means for the buffer,
    so it is not a fault against one; the behaviour dates from 2013;
    no wrong value and no failed restart follows from it;
  * the entry holds the options A, B and C for Frans, A recommended
    (any failure of the storage, a read's too, drops the buffer).
* 11:30 036-02's entry on `main`, with a pointer in 035-10's section
  12; 022 and the items index say that the C clone continues in
  bergdb-c.
* 11:35 The C port's integration repository and package clones made;
  the packages A (Opus high), B1 (Opus xhigh) and C (Opus xhigh)
  started; B2 follows A's first landing. The usage at 11:27: 12 % of
  the week, Fable 19 %.
* 11:37 to 12:52, stage 1, on the integration branch `035-stage1` (a
  local repository; nothing of it on `main`):
  * 035-11, the design: `FileStream`'s open with generations came out
    simple (the stream read from its end as a chain of files; the open
    changes no file), checked by an executable model; the interface
    commit, `BEFORE COMMIT OK`;
  * an independent review of the design found one S1, four S2 and two
    S3, all confirmed against the code and corrected: the S1 was in
    the anchor's rule after a cut of the front, the part that was
    argued and not run (the block handed to reclaim could lie after
    the cut, and a second crash then left a sound database without an
    anchor); a second exhaustive model, of the handoff from the start
    to reclaim, fails the first rule and passes the corrected one;
  * landed there, each with `BEFORE COMMIT OK`: step 2's tail model
    (on today's code 32,047 of 32,966 cases fail the new contract, by
    six checks; with a stand-in start that cuts at P all pass),
    package C1 (`StreamEnd`, the one place of the rule "what is
    whole"), package B (the write buffer) and step 1's texts (the
    contracts in `AppendOnlyStream`'s Javadoc and 014-01; format 10
    and the start as replacement files in 035-12, `texts/`);
  * package A (`FileStream`) is done on its branch `s1-a`, its own
    gate passing; it is merged after the fixes below, as it makes
    `before-commit.sh` fail in 29 named tests until package C2 and
    the tests' package; C2 (format 10 and the start) is in work;
  * independent reviews of `StreamEnd` (two overflows near
    `Long.MAX_VALUE` and three gaps in its tests; a fix is in work)
    and of `FileStream` (running); a second review of the design's
    correction runs.
* 11:46 to 12:44, the C port, on its integration branch
  `port-2026.6`: the packages A, B1 and B2 landed whole. `pe.c`
  (2,691 lines, with the short way) gives Java's bytes on the vectors
  both ways and on 17,255 traced transactions. 60 of 594 unit tests
  fail on the branch, all of the packages C (in work) and D; D and E
  follow C.
* 11:58 The study of the Pub layer in C is written: 1,897 lines, a
  second header on top of the Core's, about 33,000 lines of C in five
  stages; it is committed to bergdb-c with the day's last chores.
* 12:03 to 13:07, the todo entries:
  * 036-01: a test bug, not the watchdog's: the test's limit file had
    a fixed week, which ended 2026-11-30 22:00; `LEAD TESTS OK`, twice;
  * 028-98, items 5 and 8: an independent review of the first commit
    found two S1, two S2 and two S3 (an abandoned start passed the new
    `zerotail` check; a failed Git command let `gate.sh`'s history
    check pass); all fixed (`fbfcc9c3`);
  * the gates on the combined tree: `BEFORE COMMIT OK (136 s)`;
    `KILL RESTART OK` twice with 1000 kills (seeds 20261207 and
    20261210), each with `ZERO TAIL OK`; `PINS OK`; `GATE HISTORY OK`
    under `sh` and `dash`; `GATE OK`.
* 13:10 036-01 and 028-98's items 5 and 8 on `main` (`7572163a`).
* 13:26 to 14:02, stage 1: package C2 (record format 10, meta version
  157, the start on `StreamEnd`, `RecoverableStream` from 2,078 to
  1,005 lines) done on its branch; 036-02's option A merged
  (`14d532b7`); the packages A and C2, with the fixes of A's review,
  merged into `035-stage1` (`ce6fb3a7`): `before-commit.sh` failed in
  34 unit tests and 7 f-tests, all waiting for the tests' package;
  "TAIL MODEL OK: 50004 cases".
* 13:37 and 13:48, two independent reviews of the start, neither with
  an S1 or an S2: Codex on package C2 (one S3, a stale comment), and
  an Opus reviewer on the corrected rule of the anchor (seven S3; its
  probe of `find()` ran up to 8 crashes in a row). The fixes landed at
  14:43 (`92d1d081`): the last block that a start reads must qualify
  as the anchor does; the randomized test goes on with new records
  after the cut, and fails with the first rule put back.
* 14:25 The tests' package, first part (`4be13bb6`): the new file
  names, forcing off gone from the tests and harnesses. Forcing always
  on: 15 apps took 260.7 s before and 256.1 s after. `LiveCopy` needs
  no change: in a probe of 300 seeds every complete copy, made in name
  order, opened as the stream.
* 14:52 The C port's package C landed whole (Db, Trans and the API;
  241 unit tests of its files pass in both builds). D and E started.
* 15:05 Package E, the tool `bergdb.core.StreamEndTool`, landed
  (`584a7286`): it shows a stream's end as a start sees it, and cuts
  at P with an option.
* 15:22 The tests' package, second part (`bdbb1abe`): the tests of the
  start and of the tail restated. **`BEFORE COMMIT OK` on the whole of
  stage 1**, 1,858 unit tests and 98 f-tests. Seven mutations of the
  start and the write buffer, all caught. The case of another
  database's records in the tail, which no seed had run, runs on every
  seed: the start cuts at the first database's end, as the header's
  check covers the database's ID and the position.
* 15:55 The C port's package D landed whole: reclaim as release
  2026.6's, its bytes equal to Java's in every workload of `cross.sh
  quick` and `cross.sh deletes`.
* 15:55 `KillBytes`' K1 took every trailing zero as the kill's; a
  format 10 record's check ends in a zero byte once in 256. Fixed on
  the branch (`1553d20c`).
* 15:58 `main` (`1ed0546c`) merged into the branch (`0b606f3e`);
  028-98's zero-tail check restated on the cut that a start reports
  (`d4e65629`).
* 16:04 The C port: `C BEFORE COMMIT OK (633 s)` on `port-2026.6`,
  the gate of the whole port against release 2026.6.
* 16:12 The review of stage 1 as a whole (Fable high): no S1; what a
  database guarantees after a crash holds through the packages
  (synced transactions kept, none in part, a refusing start of the
  Core changes nothing, repeated crashes converge; 424 starts over 106
  crash images, 120 crash images through the Pub API on files with
  reclaim over up to 38 generations). One S2, the bound of the tail
  (section 3), and S3s in the documents and the tests.
* 16:23 The documents brought in line with the code (`77e68207`; the
  class files byte for byte the same): the order of the two cuts at a
  start (the tail's first), stale Javadoc, the step records'
  differences carried into 035-11 as dated sentences, and the Pub
  guide's text for stage 1 as a commit of its own (`997c888d`).
* 16:43 Codex's review of package B, the write buffer: five findings
  (a failed cut left the buffer usable; record ends packed in a way
  that fails at positions of 2^61; the two appends of a failed join; a
  failed cut of the front; an `Error` from a read under 036-02's
  option A). Fixed at 17:30 (`fac6101b`), each shown failing first,
  but the third, kept (section 3), and the fifth, written into 036-02
  (its section 6) for Frans's choice.
* 17:05 The deeper checks on the branch (035-12, `step-6-levels.md`):
  `LEVEL 1 OK` to `LEVEL 4 OK`, `KILL RESTART OK` with 1000 kills,
  `APPS OK`, no leak, the contract's `GATE OK` with no statement and no
  pinned file changed. `StreamDigest` got a mask for the record's
  format field and check (`101be65e`): against `main` the digests of
  48 streams differ unmasked and are identical masked, with the meta
  block's version masked too, so stage 1 changes the stream's bytes in
  those fields only.
* 17:07 The bound corrected (`d1f20020`, `34687f5c`; the creation's
  bound the same way). With the old bound put back, 7 of 38 `StreamEnd`
  tests and 14 of 50,028 cases of the tail's model fail.
* 17:49 Codex's review of the two late fixes: no sound database
  refused under the new bound, seven mutations of it caught; two
  findings, the pass-through of three exception types at the cut
  (section 3) and a sentence of the bound's argument; fixed at 18:22
  (`f36c67bd`).
* 18:17 **The last gate**, on `d64ad0f8` (035-12, `step-6-levels.md`,
  section 9), with no failure: `BEFORE COMMIT OK (202 s)`, 1,871 unit
  tests and 98 f-tests; "TAIL MODEL OK: 50028 cases"; `LEVEL 1 OK`,
  `LEVEL 2 OK`, `LEVEL 3 OK`, `LEVEL 4 OK`; "KILL RESTART OK: 1000
  kills and 55 exits"; `APPS OK`; no leak; `GATE OK` (254 theorems, 144
  pinned). The change after it (`61f5441e`, the cut's failure path)
  has `BEFORE COMMIT OK`, "TAIL MODEL OK: 50028 cases" and "KILL
  RESTART OK: 200 kills" of its own.
* 18:23 **Stage 1 is whole on the local branch `035-stage1`**: 108
  commits over `main`, 108 files, 35,015 lines added and 6,012
  removed; nothing of it on `main`. It holds 035-11 (the design) and
  035-12 (the build record, one file a step).
* 19:23 The C port's long runs so far (bergdb-c, `port-2026.6`,
  `4590850`): `CROSS full OK` (498 workloads), `CROSS deletes OK`
  (190), `CORRUPTSET OK` (6,709 copies), `POWER OK` (3,007 crash
  images, no acknowledged byte lost), `random.sh` to seed 800, `GCC
  OK`; one difference of `corrupt.sh`, in a tool's message, fixed.
  `long.sh` and `random.sh` from seed 801 are left.
* 20:00 The full level of the tail's model ended: "TAIL MODEL OK:
  5188867 cases", none failed. It ran on `a5b82f15`, the packages A
  and C2, before the reviews' corrections and the bound's: the full
  level has not run on the branch's head (`eb12e7f9`).
* 20:22 The usage: 43 % of the week, the Fable week 53 %.
* 20:34 The C port's packages are all landed on `port-2026.6`: `C
  BEFORE COMMIT OK` again after the last code fix; `LONG RUN OK`
  (200,000 transactions), `CORRUPT OK` (144 variants), `random.sh` to
  seed 1680. The lead moved bergdb-c's `main` to the branch and added
  the study of the Pub layer in C as its plan 03.
* 21:12 The C port's report is bergdb-c's plan 04: 139 files, 23,643
  lines added and 8,144 removed (in `src` 6,601 and 2,877); five
  faults found in C and two in the harness, all fixed, none in Java;
  `random.sh` to seed 1920 equal to Java's, 1921 to 2000 not run.
  bergdb-c's `main` holds it. No agent ran after 21:12.
* 22:05 After the week's reset the lead started `week.sh` and
  `night.sh` on `main` (`e0e0a67b`), both at a low priority, beside
  the full level of the tail's model on the stage's head.
* 02:25 (8 December) `NIGHT OK (260 minutes)`, 21 steps.
* 03:18 The full level of the tail's model on the stage's head
  (`eb12e7f9`): "TAIL MODEL OK: 5204387 cases", none failed, 4,985,317
  in memory and 219,070 on files. The branch's record has it
  (`cf235423`, text only). Every check of stage 1 has now run on its
  final code, at every level.
* 04:52 `WEEK OK (406 minutes)`, 14 steps: the apps (soak and kills),
  `kill-restart.sh` twice with 1,000 kills, fuzz, the harness soaks,
  the app traces, `ANDROID OK` (1,786 tests), `LARGE RECLAIM OK` (10
  million keys, 100 million transactions, 193 cuts) and the large
  conformance set.
* 11:43 Frans stopped the lead's check-ins and looked at the work; the
  session went on with him. No agent and no run was active from 04:52
  to 12:52.
* 12:28 to 13:20, the C clone, with Frans. Its documents are the items
  of a series of its own, `items/` 001 to 004 with the prefix `bergdb-c`
  (bergdb-c `9b311c0`). Every citation of a bergdb item there carries
  the prefix `bergdb-` (bergdb-c `f17bc76`: about 2,510 citations in 185
  files, comments and prose only, the strings that equal Java's texts
  left; `C BEFORE COMMIT OK (314 s)`). The repository is on GitHub as
  `bergdb/bergdb-c`, private, its `main` pushed at `f17bc76`.
* 13:20 A new lead started for 8 December; this lead closed (section
  7).
* 13:22 [items/readme.md](../readme.md), section "Names": the series
  here has the prefix `bergdb`, written from other repositories
  (`bergdb-024-01`); an item defines its series of subitems.

The reviews of stage 1, in all, each finding fixed on the branch or in
section 5:

* Codex on the design, 035-11: one S1, four S2, two S3.
* Codex on `StreamEnd`: two overflows near `Long.MAX_VALUE`.
* Codex on `FileStream`: two S2 on a failed cut, a gap in the crash
  harness.
* Codex on package C2: one S3.
* An Opus reviewer on the anchor's corrected rule: seven S3.
* A Fable reviewer on the whole: one S2, the bound.
* Codex on package B: five findings.
* Codex on the two late fixes: two findings.


## 5. Waiting for Frans

Stage 1 (the local branch `035-stage1`):

1. His word before any code of stage 1 lands on `main`. The lead's
   recommendation: after the checks on Linux (point 12) and the timing
   (point 13).
2. 035-10's decision 8, the release: stage 1 is built for 2026.7,
   where the storage model is since 2026-11-30; whether it ships in
   2026.7 is settled when it lands.
3. The bound of the tail, changed from 035-10's W to W plus the
   header's span (section 3): his to overturn.
4. From 035-11's section 8:
   * the refusal for a creation with other bytes at position 0: the
     branch builds `DatabaseNotCreatedException`, and five Pub tests
     follow it in `da99ac6d`;
   * the form of the cut's report in the Pub API: the branch has it in
     the Core's `StartInfo` only, so a Pub user is told of no cut; the
     Pub layer's index manager makes its checks after the Core's cut,
     so a start that it refuses has made the new file at P;
   * whether a dead file may be deleted without a check of its bytes:
     the branch does so.
5. `cutTail` in `AppendOnlyStream`: a default method that throws, on
   the branch; the review of the whole proposes an abstract method, as
   a provider without it starts until its first crash with a tail.
6. The meta block's version, 157 on the branch.
7. The tool `StreamEndTool` is in `bergdb.core`, as it needs the
   Core's record check, and so in the release jar.
8. R6's new words: proposed in 035-12, `texts/r6.md`; 010-04 is not
   edited.
9. The Pub guide's text for stage 1 (`package.html`; `997c888d` and
   the bound's sentences in `34687f5c`), written for his reading.
10. 036-02: option A, B or C (the entry, section 3), with what option
    A does with an `Error` from a read (its section 6, on the
    branch).
11. The documents' step, after his word: 027-03 and 027-11 replaced by
    the texts of 035-12; four sentences of 030-26 that stage 1 makes
    untrue (035-12, `step-6-levels.md`, section 6); the entry in
    `releases/next.md`.
12. Stage 1's checks on Linux: not run. Forcing a directory, the order
    of the files' names and what a kill leaves differ from this
    machine's file system. The lead's session had no access to a Linux
    machine today; the run needs his word for a server or a container.
    The lead's recommendation: `before-commit.sh`, the tail's model,
    the storage's tests, `kill-restart.sh` and the apps that kill,
    before stage 1 lands.
13. Timing, 035-10's step 8: not run; it needs a quiet machine. (The
    full level of the tail's model on the branch's head, left on
    2026-12-07, ran in the night: section 4, 03:18.)
14. One review prompt, for a second review of the design's correction,
    was stopped by Codex's content filter. It was not reworded (013-04,
    section 9); an Opus reviewer made that review.

The C clone, bergdb-c (a local repository; nothing on GitHub):

15. It is at release 2026.6 on its `main`, the packages A to E, with
    `C BEFORE COMMIT OK`, the long runs of section 4 and its report
    (`bergdb-c-004`). Frans decided on 2026-12-08: it is `bergdb/bergdb-c`
    on GitHub, private to start with, public later. Open: the licence,
    version tags, and what is done before it is public (a licence file,
    the local paths in its scripts' defaults and its items, a short top
    of its readme for a visitor, the wording of its items, a run on
    Linux, a statement of what is not ported).
16. From its plan (section 11):
    * whether C gets `maintain()` at 2026.6; the plan leaves it out,
      and two of Java's reclaim tests wait for it;
    * whether a transformation callback may fail in C; Java now refuses
      the transaction, C's callbacks return nothing, and the plan keeps
      them;
    * whether C's write buffer stays fixed at 10 MB or grows as Java's.
17. The Pub layer in C: the ten decisions in the study's section 5.2,
    the first of them whether and when to build it.

From 006-38:

18. The restated statement of 2026-11-27 and the draft of 030-26 (the
    local branch `028-97-030-26-current`); the Javadoc's three
    wordings.


## 6. Summary, 8 December 07:00

**Done.**

* Stage 1 of 035-10 is built, reviewed eight times and tested at every
  level, on the local branch `035-stage1` (`cf235423`; 109 commits
  over `main`; not pushed; nothing of it on `main`). Its last gate, the
  four level scripts, `kill-restart.sh` with 1,000 kills, the apps,
  the contract's gate and the full level of the tail's model
  (5,204,387 cases) all pass on the final code (section 4; 035-12).
* The C clone is at release 2026.6 in its own local repository,
  bergdb-c, with its gate, its long runs and its report (section 4).
* On `main`: 028-98's items 5 and 8, 036-01 closed, 036-02 opened.
  `NIGHT OK` and `WEEK OK` on `e0e0a67b`.

**Went ahead by default.** Nothing: no decision of class 2 was open.
The lead's own decisions of the day are in section 3; the one that
changes a stated rule is the bound of the tail (section 5, point 3).

**Waits for Frans.** Section 5, its 18 points. The first is his word
on landing stage 1; points 4 to 10 are the questions that its landing
settles or needs.

**The lead's proposal for next**, in this order:

1. Frans reads section 5 and answers points 1 to 10, or names the
   ones to talk through.
2. Stage 1's checks on Linux (point 12), when he gives a machine.
3. Timing (point 13): `timing.sh` on `main` and the comparison of
   stage 1 against `main` at 1M and 10M keys, at a time when the
   machine is quiet; the lead starts it when he says the machine is
   free.
4. After his word on point 1: the documents' step (point 11), the
   landing's privacy check, the gates on the combined tree, and the
   landing on `main`.
5. The C clone's decisions (points 15 to 17), in his time.


## 7. Outcome

The lead closed on 2026-12-08 at 13:23; the next lead started at 13:20.

* **The plan's four parts** (section 2) are done as far as they go
  without Frans's word. Stage 1 of 035-10 is whole on the local branch
  `035-stage1` (`cf235423`, not pushed, nothing of it on `main`), with
  every check of section 4 on its final code. `week.sh` and `night.sh`
  passed on `main` (`e0e0a67b`). The C clone is at release 2026.6 in
  its own repository. 036-01 is closed, and 028-98's items 5 and 8 are
  on `main`.
* **Not done**, each waiting for Frans: the landing of stage 1 and its
  documents' step, its checks on Linux, timing (section 5, points 1 and
  11 to 13).
* **Decided by Frans on 2026-12-08**: the rules for item IDs across
  repositories ([items/readme.md](../readme.md), "Names"), and the C
  clone's place on GitHub (section 5, point 15).
* **Handed to the next lead**: the branch `035-stage1` with its gate
  lines (section 4), section 5's list, and the preparation of bergdb-c
  for going public (point 15), which Frans asked for on 2026-12-08 and
  which is not started.

