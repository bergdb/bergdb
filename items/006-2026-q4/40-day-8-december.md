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

