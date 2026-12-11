# 006-40 Day work, 8 December 2026

Created 2026-12-08 by Frans Lundberg. Status: open. The plan for the
lead's day of 2026-12-08 (lead-1208), a Tuesday: the plan, the
decisions, the progress and the outcome. The way of working is
013-04's (the lead).


## 1. The request

* lead-1208 started at 13:20 and took over from lead-1207, which
  closed at 13:30 (006-39, section 7). `main` at `cd071ea9`, clean,
  equal to `origin/main`; its code is `e0e0a67b`'s: `NIGHT OK` and
  `WEEK OK`, no known bug. No agent and no detached run was alive.
* Stage 1 of 035-10 is whole on the local branch `035-stage1`
  (`cf235423`, not pushed). What waits for Frans is 006-39's section 5,
  18 points, carried here unchanged.
* The C clone is the repository bergdb-c since 2026-12-07, private on
  GitHub since 2026-12-08. Frans asked on 2026-12-08 that it is
  prepared for going public while it is private.
* The week's usage was 2 % at 13:20, the limit 50 %.


## 2. The plan

1. **bergdb-c, prepared for going public.** The parts that need no
   decision of Frans, by two agents in clones, on branches, with the
   C gate where code or scripts change; the lead reads the diffs and
   lands them on bergdb-c's `main`:
   * the local paths in the current files replaced: the stress
     scripts' default output directory becomes one under `build/`,
     the readme and the items name no path outside the repository;
   * a short top of `readme.md` for a visitor: what it is, its state,
     how to build and test it, its relation to bergdb;
   * a statement of what is not ported and of the released bugs of
     2026.6 that are in C or not checked in C, from its report (004);
   * a reading pass of all text by the rules of a public repository
     (decisions and facts, no conversation, no private data), with
     the clear cases fixed and the rest listed.
2. **Stage 1 of 035-10**: nothing starts before Frans's word on
   006-39's section 5.


## 3. Decisions

The lead's (class 1):

* 13:25 Two agents for part 1, with disjoint files: the readme, the
  scripts and the code's comments (Opus high, with the C gate); the
  items (Opus xhigh, text only). Nothing is pushed by an agent.

Frans's (2026-12-08, 13:28):

* bergdb-c has the same licence as bergdb, the Apache License 2.0:
  `LICENSE` copied, a `NOTICE`, and the readme's paragraph on
  copyright, licence and the name.
* bergdb-c's history is not rewritten. Its local paths show a
  directory layout only; the current files lose them.
* bergdb-c's items 001 to 003, written as briefs for agents, are
  kept. The reading pass fixes what is private or untrue in them and
  says at each one's head what the document is.
* bergdb-c's version tags and the moment it becomes public are
  decided later.
* The server s1 is used for the runs on Linux.
* bergdb-c comes first for now; stage 1 of 035-10 and 006-39's
  section 5 wait.

The lead's (class 1), after them:

* 13:32 A third agent builds and tests bergdb-c on Linux (s1), on its
  own branch from `f17bc76`: the gate with the cross tests against
  Java's release 2026.6 built there, the stress scripts in their
  short forms, and the gate again on macOS with the final code.

Frans's (2026-12-08, 13:52 and 13:56):

* The fixes of RB-005, RB-008, RB-012 and RB-014 are not ported to C
  now. They are fixed before bergdb-c is public. The findings are
  noted in bergdb-c (its readme, 004's section 5, and its list of what
  is done before it is public).
* The work on bergdb-c pauses when the run on Linux is finished: the
  Java work comes first.

Frans's (2026-12-08, 13:59 and 14:17):

* The rest of the day's work on bergdb-c is done without him: the
  Linux work is landed by the lead, and a question that is his goes on
  bergdb-c's list of what is done before it is public.
* Stage 1's two open checks are run before he reads 006-39's section
  5, which he does on 2026-12-09 or later in the week: its timing
  against `main` (035-10's step 8: CORE, the pause probe and
  `performance.sh ab` at 1M and 10M keys, on this machine when it is
  quiet, in the night), and its checks on Linux on s1 (006-39, section
  5, point 12), once bergdb-c's run has left that machine. Nothing of
  stage 1 lands before his word.

The lead's (class 1), in the evening:

* 20:50 `night.sh` and `week.sh` run in the night on a clone of
  `035-stage1` (`cf235423`), at a low priority, `week.sh` from 22:05:
  on the branch the level scripts, the kills, the apps and the models
  have run, these two scripts as wholes have not, and their reports
  belong to what Frans reads before his word on landing. No code
  landed on `main` today, so no `night.sh` of `main` is due.
* 19:25 No start on a large database is timed now: the timed scenarios
  read 50 MB before the stream's end in both builds, within the range
  of start sections that is measured and cited; a start section
  shorter than W is outside it.

Waiting for Frans (class 3): 006-39's section 5.


## 4. Progress

* 13:20 lead-1208 started; lead-1207's hand-over read and checked
  against the repositories (`035-stage1` at `cf235423`, bergdb-c's
  `main` at `f17bc76`, equal to its origin).
* 13:25 Two agents started on part 1 (the readme, scripts and
  comments; the items), each in its own clone. 13:28 Frans's decisions
  (section 3); 13:32 the agent for Linux started.
* 13:33 The items' pass reported (bergdb-c, branch `public-prep-b`,
  four files, +98 -76, read by the lead): the local paths of 001 and
  004 are `$REPO` and `$W`, defined in 001's section 4; a dated note
  at the head of 001, 002 and 003 says what each is; 001's status and
  its open decisions O1 to O3 and O9 carry the facts of 2026-12-08;
  003's sentence that `maintain()` is part of the port corrected (it
  is left out). No quote from a conversation was found. bergdb's 022
  and the items' index said bergdb-c was local with no licence
  decided: brought up to date.
* 13:37 The readme's branch reported (bergdb-c, `public-prep-a`; its
  gate `C BEFORE COMMIT OK (312 s)`; read by the lead): `LICENSE` byte
  for byte bergdb's, `NOTICE`, the readme's section on copyright and
  licence; a top of about 50 lines for a visitor, the record kept
  under "The record of the port"; no local path in a current file, the
  seven stress scripts write under `build/stress/` by default; a new
  section on what is not ported and on the released bugs of 2026.6,
  checked against C's code that day: C has RB-005, RB-008, RB-012 and
  RB-014 (it ports the release as released), not RB-009 nor the four
  of `maintain()`; RB-013's nearest case in C is not checked.
* 13:45 LANDED ON bergdb-c's `main`: `3550537` (`f17bc76` and five
  commits: the two branches and the lead's paragraph in 004's section
  5, which did not name RB-005), `C BEFORE COMMIT OK (317 s)` on the
  combined tree, no private data in the tree or the messages; pushed
  to the private repository. The agent for Linux brings its branch
  onto it.
* 14:18 An agent prepares the timing of stage 1 (a driver, tried with
  small settings; the lead starts the run when bergdb-c's work on this
  machine is done): stage 1 against `main` directly, then `timing.sh`
  of `main` against release 2026.6, then a start's time if an existing
  scenario measures it.
* 14:36 The timing's driver is ready: tried with small settings, each
  of its three runs passed (no measurement). The reference `main` is a
  local tag on `main`'s head in the clone of `035-stage1`, which
  `timing.sh` takes as its `REFTAG`; no script is changed. A start's
  time is in two existing restart scenarios (`r-100-fin` at 1M keys,
  the `r-1k` pair); their start section, about 50 MB, is larger than W,
  so they show little of stage 1's longer walk.
* 16:15 The run on Linux reported (bergdb-c, branch `public-prep-linux`,
  five commits, read by the lead). On s1 (Ubuntu 26.04, x86-64, clang
  21, OpenJDK 27) `C BEFORE COMMIT OK (403 s)`, the cross tests against
  Java's release 2026.6 built there: C's files are Java's byte for byte
  on Linux too. The stress scripts in their short forms pass there
  (random 1 to 40, corrupt, the whole corrupt set, allocfail, a long
  run of 20,000 transactions, the power model, gcc). One change in the
  library, a feature macro for glibc in `plat.c`; the rest in the
  build, the gate's Linux forms of its macOS steps and the tests. Four
  faults that macOS did not show, none in the library (a `qsort` of a
  NULL array, an argument read before the call beside it set it, a
  clock in a returned frame, a copy from NULL), and one script that
  expected macOS's wording of `cmp`: fixed. Forces are `fsync` on
  Linux in C and in Java, shown by a trace. The lead's decisions on
  what it left open: the gate's compiler on Linux is clang, and gcc's
  LTO build, which gives about ten false warnings in the library, is
  not a gate; LeakSanitizer stands in for macOS's `leaks`; the run's
  directory on s1 is deleted.
* 16:25 LANDED ON bergdb-c's `main`: `534118f` (`3550537`, the five
  commits of the run on Linux and item 005), `C BEFORE COMMIT OK
  (313 s)` on the combined tree on macOS, no private data in the tree
  or the messages; pushed to the private repository. bergdb-c-005 is
  the list of what is done before the repository is public: the four
  fixes with Frans's decision, RB-013's nearest case, the text to read
  once more, what is Frans's (the moment, the tags), and the last
  check. The work on bergdb-c is paused from here (section 3).
* 16:20 An agent runs stage 1's checks on Linux on s1 (the branch as a
  bundle; `before-commit.sh`, the tail's model, the storage's tests,
  `kill-restart.sh`, the apps that kill), with this machine left quiet
  for the timing.
* 19:22 TIMING OF STAGE 1 DONE (035-10's step 8), on this machine,
  quiet for each run (95 % idle or more), the timing agent's driver
  around `timing.sh`. No alert in any run.
  * **Stage 1 (`cf235423`) against `main` (`197f133a`)**, 16:22 to
    17:33, `TIMING OK`. CORE: median 0.250 against 0.250, ratio 1.000.
    The pause probe: longest get or commit 13.5 ms against 30.1 ms
    (guide 50 ms). `performance.sh ab`, the release suite, 3 runs at 1M
    keys and 2 at 10M: commits per second 134,637 against 136,304
    (`w-uni-100-fin`, -1.2 %), 191,614 against 192,999
    (`w-uni-100-inf`, -0.7 %), 77,682 against 78,094 (`w10m-fin`,
    -0.5 %), 141,046 against 141,874 (`w10m-inf`, -0.6 %); the reads
    and scans of `read-100` between -1.0 % and +0.8 %; the start of
    `r-100-fin` (1M keys, a stream of 3.6 GB, read from 50 MB before
    its end) 1.560 s against 1.559 s; the restarts inside the write
    scenarios between -4.8 % and +5.7 %, with a spread between runs of
    up to 9.5 %.
  * **The start alone, stage 1 against `main`**, the principal suite's
    two restart scenarios (100,000 keys of 1 kB, 3 runs each), 19:18
    to 19:22: 0.560 s against 0.581 s (`r-1k-fin`), 0.574 s against
    0.569 s (`r-1k-inf`). A first try at 18:21 was refused, as a job of
    macOS held the machine at 84 % idle for 15 minutes.
  * **`main` (`197f133a`) against release 2026.6**, 17:33 to 18:20,
    `TIMING OK`: CORE ratio 1.000; pauses 12.9 ms against 12.1 ms;
    commits per second +3.5 % to +9.6 % in the six scenarios,
    `get_latest` +5.2 %, the forward scan +4.0 %; the start 1.565 s
    against 1.562 s.
  * What the figures say: stage 1 costs about 1 % of the write
    throughput (the record's check) and nothing that these runs can
    tell apart from noise in reads, pauses and starts. What they do
    not cover: a start section shorter than W, where stage 1's start
    walks further than `main`'s (the scenarios read 50 MB, more than
    W, in both builds); a cold start at 10M keys and more; Linux (no
    timing was run on s1). The reports and the comparisons are in the
    run's directory on this machine, kept until stage 1's record
    (035-12) has them.
* 19:25 Stage 1 on s1 so far (the agent's notes; its report is to
  come): `BEFORE COMMIT OK` (376 s; the package `unzip` installed for
  the build), `TAIL MODEL OK` (50,028 cases), the storage's tests
  (`POWERLOSS`, the crash points, ten tests of `night.sh`'s),
  `KILL RESTART OK` (1,000 kills, seed 20261207; ten starts cut a
  tail, 3,488 bytes in all), the f-apps; the apps that kill are
  running. ext4 lists the stream files in no order, and the runs pass.
* 20:45 STAGE 1'S CHECKS ON LINUX DONE (006-39, section 5, point 12):
  every check passes on `035-stage1` at `cf235423`, unchanged. The
  machine: s1, Ubuntu 26.04, kernel 7.0, x86-64, 2 vCPUs, 3.8 GB, ext4,
  JDK 27; one heavy run at a time, 16:25 to 20:40.
  * `before-commit.sh`: `BEFORE COMMIT OK (376 s)` (1,872 unit tests,
    98 f-tests, 14 demos).
  * The tail's model, `stress/tail-model.sh`: `TAIL MODEL OK`, 50,028
    cases, and 50,448 with a second seed.
  * The storage's tests: level 3's power-loss step at its full level,
    `POWERLOSS OK: 8 seeds, 488 cold recoveries; negative controls
    caught`; `FileStreamCrashTester`, `CRASH POINTS OK` three times
    (291, 151 and 77 lives); ten of `night.sh`'s tests of the stream's
    end, the tail, a corrupt stream, storage faults and the storage's
    contract.
  * `stress/kill-restart.sh 1000`: `KILL RESTART OK`, twice (seeds
    20261207 and 20261208): 1,000 kills each; 10 and 11 starts cut a
    tail (3,488 and 20,072 bytes), none of zeros only.
  * `stress/apps.sh kill 1`: `APPS OK` (5,155 s); `stress/apps.sh
    quick`: `APPS OK` (52 runs).
  * The level scripts' Java steps on files, at their full levels
    (`RestartStress`, `ReclaimReaders`, `LargerThanMemory`,
    `InterruptStress`): pass; level 2's run with a heap of 2.9 GB for
    4 GB, for the machine.
  * What the runs show of the platform: forcing a directory works on
    ext4 in every run; ext4 lists the stream files out of the order of
    their names, and every run passes, so `FileStream` does not rely on
    it; a kill leaves a torn tail and never zeros there (on macOS it
    can leave zeros), which the start cuts as any tail up to W.
  * Left out: every step that needs Lean; the steps that need a heap
    of 8 GB or more (`RestartInvariance`, `LoadTest`); the steps on
    memory streams; the tail's model at its full level (7 hours on
    this machine); a real power loss.
  * One fault of the setup, not of stage 1: the build needs `unzip`,
    which the server lacked (installed; 036-03 registered). One
    difference that is the test's: `FileHandling` accepts two cases of
    read-only files there, as the runs were root's.
* 20:50 `night.sh` started on a clone of `035-stage1` (`cf235423`);
  `week.sh` starts there at 22:05. No agent runs.
* 21:05 A FINDING OF THE NIGHT RUN ON STAGE 1, FIXED ON THE BRANCH.
  `night.sh`'s step `core-build` failed on `cf235423`:
  `FileStream.testLayoutVectors`, a test of stage 1's step 3, reads
  `doc-files/open-vectors.txt` beside its class, and
  `stress/core-build.sh` put only classes in the jar of the Core built
  alone, where `build.sh` puts the packages' other files in its jars
  too. A fault of the harness, not of the storage: `before-commit.sh`
  passes on the same code. An agent fixed `core-build.sh` in a clone
  (it copies those files by `build.sh`'s rule; +14 -1) with a line in
  035-12's log; its gates `CORE BUILD OK` (1,119 unit tests, 77
  f-tests) and `BEFORE COMMIT OK`; read by the lead. The local branch
  `035-stage1` is at `78640ee8` now, `cf235423` and that one commit.
  The timing and the checks on Linux were made on `cf235423`; the
  commit changes no Java code. The night run goes on with its other
  steps on `cf235423`; `week.sh` starts on `78640ee8`.
* 00:24 (2026-12-09) The night run on stage 1 (`cf235423`) ended:
  `NIGHT FAILED: core-build` (214 minutes, beside the week run). 21 of
  its 22 steps passed: `before-commit`, `transcheck`, the four level
  scripts, the day's tail model (49,627 cases), the count gates, the
  Lean tests, the tree tests, the night tests, the harness soak, the
  fuzzing and the unlink fuzzing, `kill-restart` (1,000 kills), the
  medium conformance and contract sets, `pecmp`, the apps' traces and
  the day's conformance and contract sets (215 traces each). The one
  failure is `core-build`'s of 21:05 above, fixed in `78640ee8`, whose
  own gate printed `CORE BUILD OK`. The week run on `78640ee8` goes
  on: `before-commit`, the quick apps and the apps' soak have passed.
* 03:45 (2026-12-09) The week run on stage 1 (`78640ee8`) ended:
  `WEEK FAILED: android` (340 minutes). 13 of its 14 steps passed:
  `before-commit`, the quick apps, the apps' soak (8,305,456 commits
  checked) and the apps that kill (513 JVMs), `kill-restart` twice
  (1,000 kills each, one with the commit check), the fuzzing and the
  unlink fuzzing, the harness soak twice, the apps' traces, the large
  reclaim run (`LARGE RECLAIM OK`, 10 million keys, 100,082,107
  transactions, 194 cuts) and the large conformance set
  (`CONFORMANCE OK`). The failure: on the Android emulator one unit
  test of 1,872 fails, `FileStreamCrashTester.testCrashPoints`, a test
  of stage 1, with an `AccessDeniedException` from `Files.createLink`
  in the test's own I/O (`CrashIo.delete`, which keeps a deleted file
  by a hard link); Android refuses the link there. 03:58 an agent looks
  at it in a clone: whether the fault is the test's, and its fix.
* 04:10 (2026-12-09) The failure on Android is the test's, fixed on
  the branch. `FileStreamCrashTester`'s own I/O keeps a deleted file's
  bytes, and makes an image's files, by hard links, which Android
  refuses to the shell's user; `FileStream` and its I/O make no hard
  link. The test's three links are now made by a helper that copies
  the file where the link is refused (one file, +16 -4, and a line in
  035-12's log). Its gates: `ANDROID OK (1868 tests, 4 skipped)`,
  `BEFORE COMMIT OK`, and `FileStreamCrashTester 1 12` with the same
  291 lives, 17,442 images and counts as before the change. Read by
  the lead. The local branch `035-stage1` is at `3a787a0d`: `cf235423`
  and the two commits of the night, neither of which changes the
  library's code.


## 5. Summary, 9 December 07:00

**Done.**

* **bergdb-c is prepared for going public, as far as it goes without
  the fixes, and paused.** Its `main` is at `534118f` on GitHub
  (private): the licence files, a top of the readme for a visitor, no
  local path in a current file, the items read and corrected, a
  statement of what is not ported and of the released bugs it has, the
  build and the gate on Linux (C's files are Java's byte for byte
  there too; no fault in the library), and bergdb-c-005, the list of
  what is done before it is public.
* **Stage 1's two open checks are made** (006-39, section 5, points 12
  and 13), on `cf235423`:
  * Timing against `main`: `TIMING OK`, no alert. CORE ratio 1.000;
    the longest pause 13.5 ms against 30.1 ms; write throughput 0.5 to
    1.2 % lower at 1M and 10M keys; reads within 1 %; the start
    unchanged (section 4, 19:22).
  * Linux (s1, ext4): `before-commit.sh`, the tail's model, the
    power-loss and crash-point tests, 1,000 kills twice, the apps that
    kill and the quick apps, and the level scripts' Java steps on
    files all pass (section 4, 20:45).
* **`night.sh` and `week.sh` ran on the branch**, which they had not.
  Each found one fault outside the library, both fixed on the branch
  with their gates: `core-build.sh` left the Core packages' resource
  files out of its jar (`78640ee8`), and a test of stage 1 made hard
  links, which Android refuses (`3a787a0d`). The other 21 steps of the
  night run and the other 13 of the week run passed, the large reclaim
  run and the large conformance set among them. The two failed steps
  passed on the fixed code; the two scripts as wholes have not run
  again on `3a787a0d`.
* 036-03 registered: `build.sh` needs `unzip` and does not say so.

**Went ahead by default.** Nothing: no decision of class 2 was left
open. The lead's own decisions are in section 3.

**Waits for Frans.**

* 006-39's section 5, as it stands, with these changes: points 12 and
  13 are done; the branch's head is `3a787a0d`, 111 commits over
  `main`, not pushed; of point 15, the licence and the preparation are
  done, and what is left is in bergdb-c-005 (the four fixes before the
  repository is public, which Java C follows when they are ported, the
  tags and the public moment).
* The first is point 1, his word on landing stage 1; points 2 to 10
  are the questions that the landing settles or needs.

**The lead's proposal for next**, in this order:

1. Frans reads 006-39's section 5 and answers points 1 to 10, or
   names the ones to talk through.
2. After his word on point 1: the documents' step (point 11, with the
   timing's figures into 035-12), the branch brought onto `main`'s
   head, the gates on the combined tree (`before-commit.sh`, then
   `night.sh` and `week.sh`), the privacy check and the landing.
3. 036-03 by an agent, at any time.
4. bergdb-c stays paused until the Java work lets it in; its next step
   is the four fixes (bergdb-c-005, section 2).


## 6. Summary, 10 December 07:00

**Done.** Nothing since the summary of 9 December: no agent and no
run was started on 2026-12-09, and `main`, the local branch
`035-stage1` (`3a787a0d`) and bergdb-c's `main` (`534118f`) are as
that summary gives them.

**Went ahead by default.** Nothing.

**Waits for Frans.** As in section 5: 006-39's section 5, point 1
first.

**The lead's proposal for next.** As in section 5. 036-03 is held
until stage 1 has landed, as it changes `java/readme.txt`, which the
branch changes too.


## 7. Summary, 11 December 07:00

**Done.** Nothing since the summary of 9 December: no agent and no
run was started on 2026-12-10. `main`, the local branch `035-stage1`
(`3a787a0d`) and bergdb-c's `main` (`534118f`) are unchanged.

**Went ahead by default.** Nothing.

**Waits for Frans.** As in section 5: 006-39's section 5, point 1
first.

**The lead's proposal for next.** As in section 5. Nothing is planned
for the weekend: without Frans's word on point 1 the lead starts no
work, and the week's usage stays where it is (14 % on 2026-12-11).


## 8. Outcome

The lead closed on 2026-12-11 at 07:30, at Frans's word.

* **bergdb-c** is prepared for going public as far as it goes without
  the fixes, and paused: its `main` at `534118f` on GitHub, private;
  what is left before it is public is bergdb-c-005.
* **Stage 1 of 035-10** is whole on the local branch `035-stage1`
  (`3a787a0d`, 111 commits over `main`, not pushed, nothing of it on
  `main`): timed against `main` (`TIMING OK`), checked on Linux, and
  run through `night.sh` and `week.sh`, whose two findings outside the
  library are fixed on the branch.
* **Waits for Frans**: 006-39's section 5, with the changes of this
  plan's section 5; point 1 first.
* **Open todo**: 036-03 (`build.sh` needs `unzip`), best done with or
  after the landing of stage 1.
* **Kept run data** for the landing: the timing's reports, the logs of
  the checks on Linux and the night and week runs' reports, on the
  lead's machine; on s1, the clone of the checks (182 MB).

