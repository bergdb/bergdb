028-89. Investigate: a pass that maintain() begins keeps the take's index nodes
==============================================================================

Status: done (2026-11-30): (a) built on the branch `028-89`
(7d94ea40), the gates green; (b) not built, as no ratio well above 2
stays. Kind: Investigate. Frans: none.
Created 2026-11-28 by Frans Lundberg.

What: after a pass that `maintain(int budget)`'s calls begin (031-04,
M1), the stream kept holds key nodes that are no longer in the state,
written after the pass's pStart by the take, and its cut keeps them.
Measured in 028-65 (2026-11-28, `main` at 78b05863, its `runs/` and
`probes/Census.java`): in every case of its sweep whose stream kept is
more than 2 times its live bytes and 400 kB over them, 83 to 96 % of
that excess is such key nodes. Two sources, by the census record by
record (028-65's `runs/stretches.txt`):

* M1 begins a pass once the startup pos has reached a, the
  application's last record. The records of M4's take before the pass,
  between a and pStart, leave index nodes dirty in their own got-dirty
  sets; the pass's records take them, their startup pos still before
  pStart. After deletes of 90 % at 200,000 keys of 20 bytes, node size
  8, sd 50 MB: the startup pos 26.4 MB before pStart at the pass's
  begin, and 5.5 MB of key nodes in the pass's 170 records, none of them
  in the state after the calls.
* The take to pEnd and then pSafe (027-13, section 1.5): in the same
  case 4.3 MB of key nodes in 22 records, 3.0 MB not in the state. With
  50 keys left of 1,000,000 (sd 50 MB, node size 30), the pass is one
  record of 544 bytes and this take writes 1.72 MB of key nodes, 1.71 MB
  not in the state: 1,754 kB kept for 14 kB live.

Why: the space a database not written to keeps after the calls: up to
6.6 times its live bytes in 028-65's sweep, at sd 50 MB (the default)
with values of 0 to 100 bytes and small nodes, and after mass deletes.
028-75's (c1) does not change it (028-65, section 4), and it bears on
(c1)'s k, which assumes that a pass leaves about 1.1 to 1.5 times V.
No promise of the Javadoc is broken.

Frans: none.

Done when: a rule is prototyped and measured with 028-65's sweep (its
`probes/sweep.sh`) and the probes of RB-006, RB-007 and RB-010 (033's
`probes/`), and either built on a branch with `before-commit.sh`, the
level scripts and `count-gates.sh g5` green, or the reason it is not
written here. The candidates, both without a format change:

* **(a) The take before a pass to the last record.** M1 begins a pass
  only once the startup pos is at the last record before it (M4 takes
  through its own records, not only to a), so that the nodes those
  records leave dirty are written before pStart and dropped by the cut.
  Each record of reclaim's makes the table's path dirty, so the
  condition must be one that a take record reaches (the startup pos at
  the last record, not D empty), or the calls would not end. At most it
  removes the key nodes of the pass's records whose startup pos is
  before pStart: 5.5 of the 13.1 MB above, 9.7 of 19.1 MB at 30,000
  keys of 0 bytes, node size 8; and most of the 1.72 MB with 50 keys
  left, as the take after that pass is of M4's records.
* **(b) The take to pEnd and pSafe in fewer records.** The take of a
  part of M4 writes at most MAINTAIN_TAKE_BYTES (256 kB) of index nodes
  beyond its share after its first transaction (`Reclaim`,
  `TransSeq.takeTo`); the 1.72 MB above took 7 such records. Where
  several of them write the same upper nodes, a take of more at once
  writes them fewer times, at the cost of a longer part (P1) and larger
  records. Whether that is the case is to be measured first.

First step: (a) as a prototype on a branch, 028-65's sweep before and
after it; then (b) if a ratio well above 2 stays.


Result, 2026-11-30
------------------

### 1. The rule: (a), built

M1 begins a pass once the take before it is done: the startup pos at or
after a, and D holding the stream's last record only, or that record's
take having written index nodes, but no more than the record left dirty.
Until then M4's take goes on to the stream's last record
(`Reclaim.passTaken`, `maintainTakeTarget`). The first condition is one
that a take record reaches: the record after a take that took every
transaction before it finds D its own record alone. D empty is never
reached, as every record of reclaim's makes the table's path dirty.

The take ends by construction (027-13, 1.10), by two changes, with no
format change:

* `TransSeq.takeTo` takes the transactions up to the first one with
  index nodes whatever their size (until now the first transaction), so
  that an M4 part's take writes index nodes unless it reaches its
  target.
* M1's second condition: `TransSeq.TransInfo.takenNodes`, the index
  nodes that a record's take wrote, set by `Db.store()` and counted in
  the record by `DbStarter` at a start. Once the startup pos is at or
  after a, every M4 part lowers D's got-dirty nodes, or the next part
  begins the pass; M3 parts, at most one a row of the table, add their
  own. Before a, the startup pos moves by at least one transaction a
  part toward a, which only the application moves.

In the sweep the second condition decided no pass: every pass began with
D holding the last record only (a line printed by the prototype when the
second condition decided: none in the sweep's 528 runs, nor in its
larger runs). The second condition decides where a part's take cannot
take all of D: with a take of one byte beyond the share
(`DbBuilder.testMaintainTakeBytes`, a hook for tests), each part takes
one transaction with index nodes, D does not shrink, and the first
condition is never reached; the pass then begins by the second, with D
of 38 records, and the calls come to rest. So it stays: without it the
end would rest on TAKE_MORE covering D once only the table's path and
the top nodes are dirty in it, which nothing bounds.

Tests (ReclaimMaintainTester): `testPassAfterTheTake`, 20,000 keys of 20
bytes at node size 8 and sd 50 MB, 90 % deleted: each pass begins with D
the last record only, and the calls keep 401,968 bytes, 1.59 times the
live bytes (1,413,344, 5.58 times, on `main`); and
`testTakeBeforeAPassOverRestarts`: a restart after every fifth call
while the take before the pass runs gives the same D's last record (its
taken and got-dirty nodes) and the same stream, byte for byte; and
`testPassWhenTheTakeNoLongerGains`: with a take of one byte and one part
a call (`Db.TestHooks.maintainMaxParts`), the pass begins by the second
condition, and a second run that restarts before every call until then,
also immediately before the part that begins the pass, writes the same
stream. The restart tests, and `testSameStreamOverARestart`, compare the
bytes that each call appends, after a sync of both runs, before a later
cut can drop them.

### 2. The figures

028-65's sweep (`probes/sweep.sh`, both parts) and its larger runs
(`runs/large-main.txt`'s cases), on `main` at b97b9e33 and on the branch
at 7d94ea40, kept/live by 028-65's census, of the runs that keep 400 kB
or more; bytes only. `main` at b97b9e33 gave 028-65's figures of
78b05863 for the IdleShapeProbe grid (the same 357 runs, medians and
largest).

* IdleShapeProbe, 486 runs: the median at node sizes 8, 14 and 30 1.41,
  1.23 and 1.19 (`main` 1.44, 1.33 and 1.25); the largest 2.04 (`main`
  6.60); above 2 one run (`main` 34). The 34 runs above 2 on `main` are
  at 1.16 to 2.04 now, median 1.57 (2.58). The largest on `main`, 30,000
  keys of 2 segments, values of 0 bytes, node size 8, sd 50 MB, 20
  rounds: 19,078,616 bytes kept, 6.60, now 4,876,576, 1.69; its key nodes
  not in the state 15.2 MB, now 1.5 MB. The review's case
  (`IdleShapeProbe 3000 2 100 50000000 20`): 1,053 kB, 1.65, now 751 kB,
  1.18; at node size 8 2,352 kB, 3.78, now 985 kB, 1.58.
* LiveProbe, 42 cases of 7 phases: the largest 1.73 (`main` 6.19),
  after the deletes of 90 % 1.64 (6.19); above 2 no phase (`main` 12).
  20,000 keys of 20 bytes, node size 8, sd 50 MB, after the deletes of
  90 %: 1,575,608 bytes, 6.19, now 401,408, 1.58; 200,000 keys:
  13,080,960, 4.87, now 4,138,672, 1.54. After the deletes of all but
  50 at sd 50 MB, node size 8: 949,616 and 711,072 bytes, now 145,952
  and 185,880.
* The larger runs, sd 50 MB, node size 30: the largest 1.49 (`main`
  1.56 after the fill and the overwrites; after the deletes of 90 % 3.29
  and 3.46 at 500,000 and 200,000 keys of 20 bytes, now 1.42 and 1.44);
  with 50 keys left 872,896, 1,753,968 and 1,800,960 bytes, now 190,296,
  139,864 and 148,544. The emptied databases keep 195,728 and 195,504
  bytes (`main` 25,088 and 8,320): the pass's padded table (M5), the
  floor of about 200 kB that the Javadoc of `maintain(int budget)`
  states, as the take after the pass's start no longer passes a meta
  block. 5 of the sweep's runs and 29 of its phases keep 10 kB or more
  than on `main` (the largest by 397 kB of 45 MB), 158 and 155 less.
* The calls: in LiveProbe they wrote 9,240 MB in all (`main` 9,253 MB),
  13,559 calls with writes (`main` 13,541); no IdleShapeProbe run wrote
  in the last 20 R, and every LiveProbe phase came to rest.

The probes of RB-006, RB-007 and RB-010 (033's `probes/`,
`runs-2026-11-27.txt`'s commands), on b97b9e33 and 7d94ea40:

* RB-007, HoleProbe 4000 20000: 208,584 bytes kept, the twin's 29,000,
  now 20,408 and 23,072; HoleProbe 20000 20000: 152,272 and 113,608, now
  17,728 and 11,976.
* RB-006's rest, TwoStretchProbe: the same on both, 18,000 and 16,160
  bytes over a fresh database.
* RB-010, StopAtProbe (stop and crash, both sizes) and FillerKillProbe:
  the same on both: no filler live, the largest |kept - uninterrupted| 0
  and 16,912.

### 3. (b) not built

No ratio well above 2 stays: the largest, 2.04 (30,000 keys of 12
segments, values of 0 bytes, node size 8, sd 50 MB, 5 rounds; `main`
2.79), keeps 11.2 MB for 5.5 MB live. Its census by stretch (028-65's
`stretch.py`): the pass's records whose startup pos is before pStart
hold 608 bytes of key nodes; the take to pEnd and pSafe, 34 records,
writes 7.0 MB of key nodes, 4.2 MB of them not in the state, most of the
4.4 MB of key nodes not in the state that the stream kept holds. That
is (b)'s part, left as it is.

028-75's (c1) assumes that a pass leaves about 1.1 to 1.5 times V: with
(a), 1.05 to 2.04 in the sweep.

### 4. The gates

On 7d94ea40: `java/before-commit.sh` BEFORE COMMIT OK;
`java/stress/level3.sh` LEVEL 3 OK (its conformance with the Lean
model's reclaim set, C-STEP's 5,593 transactions); `java/stress/count-gates.sh
g5` COUNT GATES OK (G5's emptied database keeps 181,208 bytes). The
sweep, its larger runs and the RB probes ran on the prototype and again
on 7d94ea40's jar: the same output. On 33d86d54, after the review's
fixes (the hook's default is the constant, so the stream is unchanged):
BEFORE COMMIT OK; LEVEL 3 OK.


Log
---

2026-11-28. Registered from 028-65's measurements on `main`.

2026-11-30. (a) prototyped, measured with 028-65's sweep and the probes
of RB-006, RB-007 and RB-010, and built on the branch `028-89`
(7d94ea40) with two tests and 027-13's 1.10, by an agent of lead-1130:
the largest kept/live 2.04, 6.60 on `main`. (b) not built: no ratio
well above 2 stays. Done.

2026-11-30. Codex reviewed the branch at ed158bf2 for lead-1130: nothing
above S3, no counterexample to the end, to P2 or to the budget in its
runs (120 workloads at lowered limits, 117 continuations after a crash
or a stop, 57 torn tails, the RB probes, G5). Its two S3 fixed on the
branch: the second condition of M1 was untested (now
`testPassWhenTheTakeNoLongerGains`, with the hook
`DbBuilder.testMaintainTakeBytes`); and the restart tests compared each
call's length and the stream kept at the end only (now each call's
bytes).
