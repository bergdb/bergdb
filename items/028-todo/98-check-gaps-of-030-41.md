028-98. Implement: the gaps in the checks that the audit 030-41 found
=====================================================================

Status: open; items 1 to 4 built and on `main` (2026-11-30); 5 and 8
built, reviewed and on `main` (2026-12-07); 6 and 7 open. Kind:
Implement. Frans: none.
Created 2026-11-30 by Frans Lundberg.

What: the audit of the proof claim against `main` (030-41, 2026-11-30)
found that every check that 030-26 names runs where the text says, and
that some new code of release 2026.7 is reached by fewer checks than
the code of 2026.6 was. The gaps, each with the part of 030-41 that
gives its evidence:

1. `ReclaimStress`, `ReclaimReaders` and `LargeReclaimRun` never call
   `maintain()`; its parts are reached by the `maint` traces,
   `InterruptStress`, unit tests and the apps (part 1).
2. `conformance.sh` has no gate that the reclaim set holds a step in a
   commit's record, a step in a part's record, and a pass; the exporter
   does not count the passes that `maintain()` begins, so it cannot be
   told whether a night's traces hold one (part 1).
3. The second condition for beginning a pass (028-89) is reached only
   by `testPassWhenTheTakeNoLongerGains`, with a hook; the test reads
   no values after the cut (part 1).
4. No trace has a key of more than five segments: L2's 16 and L9's 147
   segments are reached by unit tests only. `level2.sh` alone runs the
   contract checker on sets with no copy; it meets copies in `night.sh`
   only (part 2).
5. `kill-restart.sh` runs on F53 only and does not report a zero tail
   that a start cut (part 3). Other environments are 035's.
6. No test covers a failed force followed by a restart in the same
   machine (part 3; 035-06, section 3.3). With the storage model
   (035-03): not to be built before its decisions.
7. The checks that only `week.sh` runs have not run on 028-89's change
   to the Core (`7817c198`); jcstress last ran for release 2026.6
   (part 4). Closed by the next `week.sh`.
8. `8837f4b3` changed five pinned files one commit before the pin file
   (`6dd13845`, merged as one branch): `lean/contract/gate.sh` with the
   tag `release-2026.6` as its base would print GATE FAILED at its
   per-commit check, though the statements and the pin agree on `main`
   (parts 2 and 4). To decide in the entry: a note in the gate's
   header, or the check made on merged branches' ends.

Why: 030's first aim is "keep it true", and 2026.7's theme is settled
foundations: proven and well tested. A check that does not reach new
code leaves the tested links of 030-26, section 5, weaker than the
text says.

Frans: none. Each is a test or a script's check; none changes a
statement, the model or the stream.

Done when: 1 to 4 each have a check that runs in `night.sh` or
`week.sh` (a functional test, no timing; `before-commit.sh` stays
fast), or the reason one is not built is written here; 5 reports the
cut; 7 has run; 8 is decided here. 6 waits for the storage model.

First step: 2 (a count in the exporter and a gate in `conformance.sh`)
and 1 (`maintain()` calls in `ReclaimStress`), as they decide what the
nightly reclaim checks reach.


Result, 2026-11-30
------------------

Items 1 to 4, on the branch `028-98-check-gaps` (from `main` at
35ac0991), one commit each (A for 2, B for 1, C for 3, D for 4). All
checks are functional. No change to the product, to `lean/`, to the
trace format (027-02), to 030-26 or 030-38; no hook added.

**Item 2 (A).** `TraceExport` prints, with reclaim, a line `Reclaim
kinds` on stdout (outside the trace): run A's records with a step in a
commit's record, with a step in a part's record, and the passes that
`maintain()` began, by M1's first condition (D of the stream's last
record only) and by its second (the take no longer gains), told by the
plan's `passD` (`Reclaim.RecordPlan`). `conformance.sh` sums the line in
the reclaim and crash sets' summaries, and the reclaim set fails if it
has no step in a commit's record, none in a part's record, or no pass
that `maintain()` began (not with `ONLY`, which runs one
configuration). `level3.sh` prints the line. On the reclaim set, 5
seeds: steps in a commit's record 532, in a part's record 813, passes
begun by `maintain()` 105 (first condition 105, second 0), in 40 traces.
The passes are all `r-maint-sd`'s (20 in seed 1); `r-maint`, with a
startup distance of 200 bytes, begins none: its iterations are the
commits'. So no new trace case was needed. The crash set: `c-maint`
has steps in parts and no pass; it is not gated. With `r-maint-sd`
removed by hand in a scratch copy, the set fails:
`CONFORMANCE FAILED: the reclaim set has no pass that maintain() began
(the line Reclaim kinds of build/traces/reclaim/*.export.txt)`.
The set's time is the same: 2 min 28 s before and after (export
87 s and check 350 s in total, PAR=4).

**Item 1 (B).** `ReclaimStress` and `ReclaimReaders` call
`maintain(budget)` in three rounds of four, from a `Random` of their own,
so that a round's transactions are those of `maint=0`: calls between
commits (one in 1 to 20 transactions, by round; on disk in
`ReclaimReaders` one in 10 to 49), idle stretches of 1 to 8 calls with
the clock moved on 0.1 to 1 s before each and no commit, and in
`ReclaimStress` calls before a restart, with the checks again before it,
and right after one; budgets at random from 1 to 200,000 (clamped to 100
to 100,000). The oracles check after them as after commits. Two changes
of the checks follow from the parts' own times: the retention window
starts at the database's time (`Db.currentTime()`), which the parts move
past the last commit's, and the lookups are at or after the first
available lookup time, which a pass's cut in an idle stretch can move
past the last commit's. `ReclaimReaders` publishes its frontier after
each call. In `level3.sh`'s step 2 (4 x 50 rounds): 153 rounds with
calls, 134,111 calls, 11,177 idle stretches, 7,699 passes begun by them,
0 failures. `LargeReclaimRun` (week.sh's long run) is left without
calls: its space envelope (6 L0 + H_R) and its clock slots are made for
the commits' path, and a pass that a call begins rewrites the whole live
data (at 10 million keys several GB), so calls there need their own
envelope and a new measure of the lane, not a small change of the same
kind.

Times (the steps of `level3.sh` full, as it runs them): ReclaimStress
10 s before (`maint=0`), 19 s after; ReclaimReaders 70 s before, 90 s
after (its disk run; the two in memory 7 and 6 s before, 8 and 6 s
after). `level3.sh` full took 11 min 17 s after (A to C).

**Item 3 (C).** `ReclaimMaintainTester.testPassWhenTheTakeNoLongerGains`
reads, after the pass that M1's second condition began and its cut,
every key of `fillSmall()` in both runs, at the latest time and at the
first available lookup time, and compares with the values put (the
first 1,800 absent, the other 200 and `/a.txt` with their values); and
again after a restart of each, whose cold reads go to the cut stream. A
changed expectation makes it fail (checked by hand).

**Item 4 (D).** `TraceExport`'s `shape=long16` gives keys of 2 to 16
segments, a quarter of them of 111 bytes, 16 segments (L2), sharing
prefixes; `shape=own1024` puts among them, every eighth key, BergDB's
own keys under `/#` of 1,024 bytes, 147 segments (L9), through
`Trans.Builder`'s internal calls. No new trace line: a key is its
segments. `treeconf.sh`'s small set has both (`long16`, `own1024`), so
`level2.sh` runs the tree checker (step 8), the contract and bridge
checkers (8b) and pecmp (8c) on them; the checkers accept them as they
are. Seed 1: 72 operations on keys of 16 segments (`long16`), 34 on
keys of 147 (`own1024`). Not done: a trace of the reclaim set with long
keys (the contract checker meets copies in `night.sh` only, as before).

**Gates**, in a clone, on the branch's tree after D (d8d62386):
`java/before-commit.sh`: BEFORE COMMIT OK (73 s); `java/stress/level2.sh`:
LEVEL 2 OK (14 min 2 s; treeconf's small set 90 traces, contract,
bridge and pecmp with 0 failures); `java/stress/level3.sh`: LEVEL 3 OK
(11 min 18 s); `java/stress/level4.sh`: LEVEL 4 OK (10 min 49 s; its
ReclaimStress with forced eviction schedules and the audit, 60 rounds
each, and its five ReclaimReaders runs, now with `maintain()`, 0
failures). After A to C, before D: BEFORE COMMIT OK and LEVEL 3 OK.
`LargeReclaimRun` was not changed, so `large.sh` was not run.

**Found**: nothing. Every new check passed on the release's code.

What is left of 1 to 4: a trace case of M1's second condition (it needs
`DbBuilder.testMaintainTakeBytes` in `TraceExport` and calls in idle
stretches; the unit test of C covers it); `maintain()` in
`LargeReclaimRun` (above).


Result, 2026-12-07: items 5 and 8
---------------------------------

Items 5 and 8, on the branch `028-98-5-8` (from `main` at 016770ff).

**Item 5.** `kill-restart.sh` reports the zero tails. A child prints,
right after its start, `INFO zeroTailStarts=1 zeroTailBytes=N` when the
start left N zero bytes at the end of the last stream file out of the
stream (`FileStream.getZeroTailRemoved()`, 028-60; the Pub database's
main stream is a `BufferedStream` over the `FileStream`); at once, as a
kill may come before the run's `INFO` line. The parent sums the lines
with the other counts and prints, after `Counts:`, the line `Zero tails:
S starts left out a tail of zeros, B bytes in all`; `kill-restart.sh`
shows it beside `Kills by phase` and `Counts`. Any number passes: the
line says what the kills met (030-41, K3.2), it is no gate. A start
after a kill that left zeros and was killed again before its first
append meets the same zeros: each start is counted. A new check,
`KillRestartHarness zerotail`, runs in `kill-restart.sh` after the
late-exit check (about 3 s): a child killed in its schedule, then 4,096
zero bytes put at the end of the last stream file; the next start must
pass its checks against the journal and count 1 start and at least
4,096 bytes, or the script fails (`ZERO TAIL FAILED`). With no zeros put
(changed by hand) the check fails, as it should. Other environments
than F53 stay 035's, as the item says.

`kill-restart.sh 300` (seed 20261207, F53, beside other sessions'
runs): SELF-CHECK OK, LATE EXIT OK, ZERO TAIL OK, KILL RESTART OK, 300
kills and 19 exits in 443 s, and "Zero tails: 11 starts left out a
tail of zeros, 1341 bytes in all". So this harness's kills meet the
zero-tail cut often, 11 starts in 300 kills, about 120 bytes each;
030-41 (K3.2) cites three in about 9,500 kills of another harness
(031-02). The 11 are counted at the start, before its checks against
the journal, so they include starts killed or abandoned before those
checks; the run did not fail, so none of the checks that ran found a
fault (the count of starts that completed them came with the review's
fixes, below). Twelve more seeds of the zero-tail check alone: ZERO TAIL OK each.

**Item 8.** Decided: the check made on merged branches' ends, not a
note. `gate.sh`'s step 5 with a base now walks the commits of HEAD's
first-parent line (`git rev-list --first-parent BASE..HEAD`), each
compared with its first parent (`git diff --name-only C^ C`), merges
included; until now it walked every commit but the merges
(`--no-merges`), each by its own diff. A branch merged into `main` is
so checked as its merge, the change it brings as a whole: 8837f4b3 and
6dd13845 are inside the merge 5b88cc80, whose change has both the five
pinned files and `statements.pin`. A branch landed by a rebase (the
common way on `main`) has its commits on the line, each checked alone,
as before; and a branch being built, before its merge, too. The
reasons: the gate then fails on no commit of `main` that the rule
allows, from any base, with no list of exceptions; a note in the
header would leave GATE FAILED for every base before 8837f4b3, to be
read away by each reader. The rule of 030-26, section 3.2, now says the
same: "in the same commit, or for a branch merged into `main`, in the
same branch". `gate.sh` is a pinned file: `statements.pin` has its new
hash (PINS OK). Checked on scratch histories with the loop as in
`gate.sh`: from the base `release-2026.6`, no commit named (before: 8837f4b3
with its five files); a linear commit that changes a pinned file with
the pin a commit later, named; a branch merged with the pin in a later
commit of the branch, not named; a branch merged that changes a pinned
file and never the pin, its merge named.

`gate.sh release-2026.6` on the branch's tree: steps 1 to 3 pass (254
theorems, the standard axioms only); step 5 passes, "the statements
pinned: 123 files of the main theorems' closure, 144 pinned", and names
no commit; before the change it named 8837f4b3 (030-41, part 4). The
gate still prints GATE FAILED with that base, from its step 4: a base
is meant to be a proof branch's base, and since a release tag many files
outside the contract package's paths have changed (items, docs, the
README), as step 4 says. That is the gate as designed, not item 8.

**Gates**, in a clone, on the branch's tree: `java/before-commit.sh`:
BEFORE COMMIT OK (83 s); `java/stress/kill-restart.sh 300`: KILL
RESTART OK (above); `lean/contract/pins.sh`: PINS OK;
`lean/contract/gate.sh release-2026.6`: steps 1, 2, 3 and 5 pass,
step 4 as above.

What is left of 5 and 8: nothing. `night.sh` runs `kill-restart.sh
1000` and prints the line from its next run; `week.sh`'s kill runs
print it too.


Review of items 5 and 8, 2026-12-07
-----------------------------------

An independent review (Codex) of ff46b403 found six faults; fixed on
the same branch, in the commit after it.

* **An abandoned start passed `zerotail`** (S1). The check looked at the
  second child's failure and its counts, which come before the
  verification, not at an abandonment. Fixed: an abandoned start fails
  it, and the child prints `INFO zeroTailVerified=1` after its checks
  against the journal, which the check requires. The check has its own
  check now: the same run with the plant `zerotail-abandon` (the second
  child abandons before its checks) must fail. With the two conditions
  taken out by hand, `zerotail` prints `ZERO TAIL FAILED: its own check,
  a start abandoned before its checks: passed`.
* **A failed Git command passed `gate.sh`'s history check** (S1, in
  the gate before 028-98 too). A BASE that is not a commit, a failed
  `git rev-list` or a failed `git diff` gave GATE OK. Fixed: the gate
  refuses a BASE that is not a commit (`git rev-parse --verify`) and
  fails when `git rev-list`, the diff of a commit or step 4's diff
  fails.
* **An interrupted `runChild()` left a child JVM running on its
  database** (S2, older than 028-98). Fixed: `runChild()` kills and
  reaps a child that lives after its watch (`watchChild()`), in a
  `finally`. A probe that interrupts `runChild()` during a kill's delay:
  one child alive after it before the fix, none after.
* **`gate.sh` failed in a clone whose path has spaces** (S2, older).
  Fixed: the paths from the repository's root are quoted.
* **030-26, section 3.2, did not state the rule exactly** (S3). It now
  says what the gate checks with a base: the commits of HEAD's
  first-parent line, each by its diff against its first parent, a merge
  as one change; a merge whose first parent is the branch has the
  branch's commits on the line, each checked alone; an octopus merge is
  one change, whose branches may bring a pinned file's change and the
  pin apart; without a base, the hashes only.
* **The result claimed that all 11 zero-tail starts passed their
  checks** (S3). The counts come before the checks; the sentence now
  says what was measured, and the line `Zero tails:` gives the starts
  that completed their checks.

A permanent test of the gate's history check:
`lean/contract/test/gate-history.sh` (a few seconds, no Lean: a
stand-in for lake), on scratch repositories, with `/bin/sh` and `dash`:
the pin in the same commit, a pin a commit late, a merge with the pin
later in its branch, a merge without the pin pinned later, a merge
whose first parent is the branch, an octopus merge with the change and
the pin on two branches, a BASE that is not a commit, a failed `git
rev-list`, a failed diff of a commit, a path with spaces. GATE HISTORY
OK; with the gate of ff46b403, four fail (the BASE, the two Git
failures, the spaces).

Gates on the fixed tree: `java/before-commit.sh`: BEFORE COMMIT OK
(91 s); `kill-restart.sh 150 20261208`: KILL RESTART OK, "Zero tails:
2 starts left out a tail of zeros, 371 bytes in all; 2 of them passed
the checks against the journal"; `kill-restart.sh 150 20261209`: KILL
RESTART OK, 2 starts, 90 bytes, 2 passed; ZERO TAIL OK in both;
`lean/contract/pins.sh`: PINS OK (`statements.pin` with `gate.sh`'s
new hash); `sh -n` and `dash -n` of `gate.sh`;
`test/gate-history.sh`: GATE HISTORY OK.


Log
---

2026-11-30. Registered by lead-1130 from the audit 030-41.

2026-11-30. Items 1 to 4 built on the branch `028-98-check-gaps` by an
agent of lead-1130 (Result).

2026-11-30. Items 1 to 4 landed by lead-1130; BEFORE COMMIT OK on the
rebased tree, whose `java/` is the tree of the branch's LEVEL 2, 3 and
4 runs.

2026-12-07. Items 5 and 8 built on the branch `028-98-5-8` by a
subagent of lead-1207 (Result, 2026-12-07): `kill-restart.sh` prints
the zero tails and checks the count; `gate.sh` checks a merged branch
as its merge.

2026-12-07. Review of items 5 and 8 (Codex) on ff46b403: six faults,
fixed on `028-98-5-8` (Review of items 5 and 8).

2026-12-07. Items 5 and 8 on `main` (7572163a), by lead-1207, after
the gates on the combined tree: `java/before-commit.sh`: BEFORE COMMIT
OK (136 s); `kill-restart.sh` with 1000 kills, seeds 20261207 and
20261210: KILL RESTART OK, each with ZERO TAIL OK; PINS OK;
`lean/contract/test/gate-history.sh`: GATE HISTORY OK under `sh` and
`dash`; `lean/contract/gate.sh` with no base: GATE OK.
