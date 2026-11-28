028-89. Investigate: a pass that maintain() begins keeps the take's index nodes
==============================================================================

Status: open. Kind: Investigate. Frans: none.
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


Log
---

2026-11-28. Registered from 028-65's measurements on `main`.
