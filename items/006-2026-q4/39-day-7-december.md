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


## 5. Waiting for Frans

* His word before any code of stage 1 lands on `main`.
* 035-10's decision 8, the release: stage 1 is built for 2026.7, where
  the storage model is since 2026-11-30; whether it ships in 2026.7 is
  settled when it lands.
* 036-02: option A, B or C (the entry, section 3).
* bergdb-c: its name on GitHub, public or private, the licence, and
  version tags.
* bergdb-c, from its plan (section 11):
  * whether C gets `maintain()` at 2026.6; the plan leaves it out;
  * whether a transformation callback may fail in C; Java now refuses
    the transaction, C's callbacks return nothing, and the plan keeps
    them;
  * whether C's write buffer stays fixed at 10 MB or grows as Java's.
* Stage 1, from 035-11's section 8 (on the branch):
  * the refusal for a creation with other bytes at position 0: the
    branch builds `DatabaseNotCreatedException`;
  * the form of the cut's report in the Pub API: the branch has it in
    `StartInfo` only;
  * whether a dead file may be deleted without a check of its bytes:
    the branch does so.
* R6's new words: proposed in 035-12, `texts/r6.md`, on the branch;
  010-04 is not edited.
* The Pub layer in C: the ten decisions in the study's section 5.2,
  the first of them whether and when to build it.
* From 006-38: the restated statement of 2026-11-27 and the draft of
  030-26 (the local branch `028-97-030-26-current`); the Javadoc's
  three wordings.
