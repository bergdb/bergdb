028-96. Investigate: the dirty count of a record with a step
============================================================

Status: done (2026-11-30), on `main`: the
count covers the nodes that a step's touch made dirty and the batch
replaced, argued from the code and tested; no record over its count. The
trace check and the statement are left (below).
Kind: Investigate. Frans: none for the investigation; the statement that
is left is his word.
Created 2026-11-30 by Frans Lundberg.

What: 030-26, section 2.7, and guarantee G9 of 030-38 say that the index
nodes of an admitted transaction's record are bounded by Java's count,
`Dag.dirtyNodeBound`, proved against the key nodes that the writer PE
writes (`keyWrites`; 030-29, 030-36, 030-37). Since "one record an
action" (031-06, 00dfd02d, 2026-11-27) a commit's record can carry a
reclaim step. The step's touch makes dirty the index nodes on the paths
of its copies and its row before the batch (`Db.touchPaths`), and a
touched node that the batch then replaces stays in the record's
got-dirty set (`Db.endOfTrans`), beside the new nodes in its place. Such
a node is not one of PE's writes: the theorems do not speak of it, the
tree checker's C-T8 does not count it (`markedKeyNodes` walks the tree
after the transaction), and `DbTesterDirtyCount` does not (its marks are
less those replaced, and it runs no step). Found by 030-41, part 2,
finding K1-1 (2026-11-30), whose reading was that the count still covers
them, not proved and not tested.

Why: the count before the go point is what keeps a record's got-dirty
set within what a later record can take (`Db.checkDirtyNodes`,
`Db.recordDirtyFits`; the action within 7/8 of the record limit, the
record within 15/16; cdd3a541). If it were too low for a record with a
step, `Db.checkTakeable` would fail the database after the go point,
with nothing written (`ReclaimRoomTester.testUntakeableRecordFails`
makes that happen on purpose): an undercount would be a bug that stops a
database.

Frans: none.

Done when: which nodes can be in the got-dirty set of a record with a
step is written here by kind, with the term of the count that covers
each and where each claim was read in the code; a unit test beside
`DbTesterDirtyCount` compares, for every record with a step, the
record's got-dirty key nodes, the touched ones included, with the count
of that record, in `java/before-commit.sh`; a record over its count, if
one is found, is kept as the test's evidence and reported as a bug; and
what is left is listed.


Result, 2026-11-30
------------------

The count covers them. By reading: the count is the nodes walked and,
on top, the nodes that can be made; a touched node is a walked node,
whether the batch keeps or replaces it, and its replacements are among
the nodes made. By test: 1,102 records with a step in the test's runs
and 38,142 in a wider search, none over its count. The margin is small
where the count is tight: in the case made for it, a record's set is 96
percent of its count, where PE's writes alone are 64 percent. The
proofs do not state it: they bound PE's writes, and the argument needs
the nodes made bounded apart from the nodes walked (section 5).

Read at `main` da596b22. The test is commit 3a32892d of the branch.


### 1. The got-dirty set of a record with a step, by kind

Each claim says where it was read.

1. A node enters the set only if it is an index node and not dirty
   (`Db.makeDirtyIfNeeded`). So a node that was dirty before the record
   is in an earlier record's set, not in this one's.
2. The marks of a record are the touch's and the batch's, in that order
   (`Db.putKvs`). The touch (`Db.touchPaths`) follows, for each key of
   `Plan.touchKeys`, the super root and the key nodes of the key's path
   at the state before the record (`Dag.followPath`). The batch
   (`Dag.putKvs`, `PeWriter`) reports the top node, the key nodes that
   it makes (`keyNodeCreated`), those that it appends to
   (`keyNodeChanged`) and those that it keeps with a node written below
   (`keyNodeOnPath`); its plan follows pointers without the pointer
   listener (`PeWriter.follow`), so it marks no other node
   (`Db.newPutData`'s listeners; `PeWriter.emit`, `append`).
3. After the batch `Db.endOfTrans` takes out of the set the nodes that
   the batch replaced, but the first `touchMarks` of them, the touch's.
   `Db.chargeStep` and the value transformations of the row and the
   table mark nothing.
4. So the set of the record, before its take adds the nodes that it
   keeps dirty (`Db.handleStillDirtyNodes`), holds:
   * (a) top nodes: the record's own, and the one before it if the touch
     found it clean, replaced and kept;
   * (b) the key nodes of the tree before the record on the paths of the
     copies' keys and the row's key, clean before it: all of them, kept
     or replaced. The replaced ones are the finding's;
   * (c) the key nodes of the tree before the record on the other paths
     of the batch, the action's keys' and the table's key's, that PE
     appends to or keeps with a write below; those that PE replaces are
     taken out;
   * (d) the key nodes that PE makes, for the copies, the row, the table
     and the action's operations: replacements, parts of a cut, joined
     nodes, new roots, new segment trees.
   No other node: none off the paths of the record's keys is marked.


### 2. The term of the count that covers each kind

5. `Reclaim.plan` gives `Db.recordDirtyFits` the action's KVs as they
   are put, after the key and the value transformations
   (`Db.executeLocked`: `transformKeys`, `transformValues`, then
   `planMaintenance`), and every KV of the plan: the copies, the row and
   the table (`Reclaim.finishPlan`). It does so for every plan with a
   step. `Plan.touchKeys` are the copies' keys and the row's, all of
   them keys of the plan's KVs (`finishPlan`).
6. The walk (`Dag.dirtyNodeBound`) and the touch are on the same tree:
   the plan reads only, and the touch is the first thing after the go
   point. Both descend alike: `searchLte` in an inner node, `searchEq`
   in a segment leaf, to where the path ends. So every key node of (b)
   is a walked node; and every node of (c) is, being on the path of one
   of the record's keys.
7. The count is `walked.size()` and, on top: for a walked node that can
   overflow its parts, max(overflows + 1, `cutPartsBound`(size +
   klongs)); the new roots above a root's parts; the new segment trees;
   and for a delete four nodes a level of its path and two levels more.
   The first term counts each walked node once, whether PE keeps it or
   replaces it. The other terms are for nodes made.
8. A walked node's replacements are within its parts
   (`PeWriter.decide`). PE replaces a node of the tree before when its
   klongs do not fit, size + 1 + added > B (one more with a bitmap),
   where the count has an overflow from size + klongs + 3 > B with at
   least as many klongs as PE adds (a put one, a replaced child its
   parts, a new tree one); or when its dead klongs pass theta, where the
   count has one overflow from dead + klongs > theta. In both PE makes
   `cutParts`(n) nodes, n at most size + klongs, and `PeWriter.cutParts`
   and `Dag.cutPartsBound` are the same function. Its other
   replacements, a join, an emptied node dropped and a root that gives
   way to its child (`rebalance`, `joinAt`, `settleRoot`), need a delete
   below; the delete's term is for them: argued in `Dag.dirtyNodeBound`'s
   comment and tested, not proved (030-29, section 4).
9. So: (b) and (c) are distinct walked nodes, at most `walked.size()`;
   (d) is at most the other terms; (a) is at most the two top nodes of
   `StoredTrans.TOP_BYTES`. The key nodes of the set are at most the
   count.
10. The cheap count, which the admission uses where it is within the
    limit (three nodes a level of a put's key, twenty of a delete's, at
    a height from the stream's length), was not argued further here; in
    the test it is 12 times the set or more wherever it fits.

What the argument uses that the theorems do not state: that the nodes
made are within the count less `walked.size()`. The theorems bound the
sum, PE's kept and written nodes and its made ones, by the whole count.
The count's comment pays one made node with a walked node's unit: the
empty segment leaf that replaces an emptied space root. A record with a
step puts its row, so its tree is not empty after it, and emptying
needs a delete, whose term is at least 12.


### 3. The cases looked for

A touched node that is neither a walked node of the count nor a write of
PE's: none found. Looked at:

* **A path that the batch restructures** (a split, a join, a new root).
  The touch walks the tree before the batch; a restructured node is of
  (b), walked; the new roots are made, counted by `rootsAbove`.
* **Copies far from the action's keys.** The count walks the plan's keys
  with the action's (claim 5).
* **A join whose other node is on a copy's path.** The node is walked
  for the copy's key. A join's other node off every path of the record
  is not touched; replaced, it is not in the set.
* **A key transformation.** The count and the plan get the keys after it
  (claim 5); a copy at a key of the action's as transformed is left out
  (`Reclaim.planStep`).
* **A part of `maintain()`.** Counted by the same call; over the limit,
  it is planned again with its first KV to copy and kept whatever the
  count. Its record can then be over the limit, not over its count;
  `Db.checkTakeable` guards it. No part's record was over the limit by
  the walk in the test.
* **The order of the keys.** `recordDirtyFits` gives the action's keys
  and then the plan's, not merged. The count is sums over the walked
  nodes and groups in hash maps (`freshTreeBound`'s comment); the test
  counts in the same order.
* **A plan without a step** (the table alone). No touch
  (`Trans.touch` is false); its set is PE's writes. It is not counted
  with the action (030-41, part 2, item 18): outside this entry. The
  test compares it too: within the walk's count.
* **The top node.** At most two in a set; one in every record of the
  test.


### 4. The test

`java/src/bergdb/core/DbTesterDirtyCountStep.java`, in `bergdb.core`'s
pack: three unit tests, 1.5 s together; functional.

**What it compares.** For every record that carries a plan: the key
nodes of the record's own got-dirty set, read in the hook `beforeApply`
(the set's nodes that the record's take did not write), with the walk's
count, and with the cheap count where that is within the limit. The test
makes the two counts as `recordDirtyFits` does, in the hook `kvApplied`
at the batch's last KV: after the touch, which changes dirty marks only,
and before the batch, on the tree that the admission walked.
`recordDirtyFits` tells no hook; none was added, and no file but the
test and the pack changed. It also checks that every node that the touch
made dirty is in the set, and that a set holds at most two top nodes.

**The runs**, at node sizes 8 and 30, with reclaim on (a startup
distance of 20 kB, a retain duration of a second):

* `testCountCoversTouchedAndReplaced`: the release's record limit; 1,500
  and 6,000 keys of one and two segments, a third never written by an
  action; actions of puts, deletes, value transformations to null and
  key transformations in the keys where the next step copies, far from
  them, of one or two operations, and calls of `maintain()`.
* `testCountCoversAtALoweredLimit`: the same at record limits of 100 kB
  and 200 kB, where the admission walks most records, with actions of
  40 to 480 puts near the action's limit, some refused.
* `testCountAtFullLeaves`: the count's tightest case with replaced
  nodes. Leaves of one group of b / 2 keys each, full but for one klong,
  with one KV to copy in each, so that the copy's klong cuts the leaf in
  two, where the count gives the leaf and two parts. The steps are those
  of the parts of `maintain()`.

**Measured** (2026-11-30; key nodes got dirty against the walk's count):

* Random actions, node size 8: 245 records with a step (109 with
  deletes, 87 with joins), 6,433 touched nodes replaced in 212 of them;
  21,336 against 242,120 in all, 9 percent.
* Random actions, node size 30: 336 records (166 with deletes, 118 with
  joins), 4,786 replaced in 295; 16,231 against 284,041, 6 percent.
* Lowered limit, node size 8: 192 records, 164 walked by the admission,
  2,855 replaced in 112; 8,731 against 48,632, 18 percent.
* Lowered limit, node size 30: 319 records, 290 walked, 4,372 replaced
  in 258; 20,836 against 46,987, 44 percent. The largest with ten
  replaced or more: an action of 95 puts with a step of 195 copies, 213
  against 250, the limit 341.
* Full leaves, node size 30: 4 records, 402 copies, 420 of the 445
  touched nodes replaced; 1,290 against 1,386, 93 percent. **The
  largest: a part's record of 117 copies, 389 key nodes, 127 of them
  touched and replaced, against a count of 407: 96 percent.** PE's
  writes alone are 262 of them, 64 percent.
* Full leaves, node size 30, one group in 16: 103 against 109.
* Full leaves, node size 8: 5 records, 668 of 684 replaced; 2,032
  against 3,113; the largest 467 against 701, 67 percent.
* Equal to the count: steps with no copy or a few, whose paths the touch
  makes dirty and the batch appends to, such as 9 against 9 and 6
  against 6. No node is replaced there; a put with no overflow is
  counted as its path.

**A wider search**, not in the test (the same runs with 25 seeds each
and two smaller databases, and the full-leaves run with 0 to 3 and 9 to
15 new keys a group and one group in 1, 2, 3, 7, 15, 16 and 31): 38,142
records with a step, none over its count; the largest with ten replaced
or more is the 389 against 407 above, the largest of the random runs 258
against 282 (an action of 170 puts with 182 copies, node size 30, the
limit 341).

`java/before-commit.sh`: BEFORE COMMIT OK (73 s), with the test.


### 5. What is left

* **The trace check C-T8.** Proposed, not made: in `lean/Check/Tree.lean`,
  `checkTx`, where C-T8 compares `markedKeyNodes p viewA i c` with
  `dirtyNodeBound p view (i - 1) (ops.map (·.1))`, add to the marked
  nodes the key nodes of the record's `TOUCH` line (`r.touch`) that are
  not reachable in `viewA` at i: the touched nodes that the transaction
  replaced. About ten lines, a fault case, and the two sums in the
  report. The `TOUCH` line holds the nodes visited, those dirty before
  the record too, so the sum is at least the record's own; by claim 9 it
  is within the count as well. The checker then covers the app traces
  and the reclaim sets, which the unit test does not run.
* **The statement.** A theorem that PE's writes and the nodes of the
  touched paths that PE replaces are together at most `dirtyNodeBound`:
  from "the nodes made are at most the count less the walked nodes",
  which is what section 2 uses. PE's output would need its replaced
  nodes, or the count its walked term shown apart. A change of a gated
  statement: Frans's word (030-41, part 2, K1-1).
* **The text of 030-26, section 2.7, and of G9** (030-38): 030-41's
  proposal; not changed here.
* **The deletes' term** stays argued and tested, as before 031-06
  (claim 8); with a touch a join can replace a touched node, and the
  test's joins (87 and 118 records with a step and joins at the
  release's limit) are far under their counts.
* **The test's count is the test's own**, made as `recordDirtyFits`
  makes it. A hook in `recordDirtyFits` would give the admission's own
  numbers; not added, as the two could be read without one.
* `testCountAtFullLeaves` rests on PE's cut of a sorted load into leaves
  of b / 2 keys; it asserts that its largest record is over three
  quarters of its count, so a change of that layout fails the test
  instead of loosening it unseen.


Log
---

2026-11-30. Registered from 030-41, part 2, K1-1, and done by an agent
of lead-1130 on the branch `028-96-dirty-count-step` (from `main` at
da596b22): the reading of sections 1 to 3, the test (3a32892d), the
wider search, `java/before-commit.sh` green. No file of `lean/` and no
statement changed; 030-26 and 030-38 not edited.

2026-11-30. Landed by lead-1130, the test and this entry; BEFORE COMMIT
OK on the rebased tree.
