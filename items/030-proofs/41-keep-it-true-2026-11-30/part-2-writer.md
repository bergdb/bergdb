# 030-41, part 2. The writer, the reads and the dirty-node bound

Written 2026-11-30. One of the four parts of 030-41, the audit of
030-26 and 030-38 against `main` ("keep it true", 030's first aim since
2026-11-20; started at Frans's word, 2026-11-30). An audit, not a
repair: no file of `java/` or `lean/` and no statement is changed, and
the edits of 030-26 and 030-38 are proposed, not made.

**What was audited.** 030-26: sections 2.1 (the writer), 2.2 (reads)
and 2.7 (the dirty-node bound), with what sections 1, 2.6, 3, 4 and 6
say of them, and section 5's items 1, 7, 8 and 14. 030-38: G1, G2, G8,
G9, G10 and G11, and the links 1, 6, 7, 10 and 12.

**Against.** `main` at d2cdada7 (2026-11-30), set against the tag
`release-2026.6` (32973c8a; its commit bbcd802f, 2026-11-23).

**How.** By reading: the diffs since the tag of `lean/`, of
`java/src/bergdb/dag` and of the writer's and the admission's code in
`java/src/bergdb/core` (`Db`, `StoredTrans`, `Reclaim`'s plan); the
statements in `lean/contract/`; the scripts; and the report and logs
of `night.sh` of 2026-11-30 (NIGHT OK, 188 minutes, on f736274b). Since
f736274b the files of `dag` and `core` changed in comments only and in
one test of `Reclaim`'s (the diff without comment lines, read).
Nothing was built. Run: `lean/contract/pins.sh` (hashes only: PINS OK,
144 files) and counts by grep. No level script, no gate.

Each fact says where it was read: (J) in the Java code, (L) in a Lean
file, (S) in a script, (N) in the logs of the night of 2026-11-30,
(G) in Git (a diff or the history), (I) taken from an item and not
checked further. Words as 006-26 has them: proved, reduced, tested.

The verdicts are: **holds as stated**; **holds, the text is stale**;
**not covered since X**; **cannot tell**.


# 1. What changed since the tag, in this part

Since the tag 71 commits changed `java/src/bergdb/dag` or `core`, and
18 files of `lean/` changed (G). The changes that touch this part:

* **One record an action** (031-06; on `main` since the merge 5b88cc80,
  2026-11-27; 00dfd02d the port, 8837f4b3 the conformance, 6dd13845 the
  contract, 97954827 the review's fixes).
  * (J) `Db.executeLocked`: every accepted action appends one record. A
    commit's record holds its action's KVs and the maintenance that
    reclaim owes, planned before the go point (`Db.planMaintenance`,
    `Reclaim.plan`): a step's copies, reclaim's row and its table. They
    are merged in key order, one KV a key (`Db.merge`; a `Bug` if a key
    is in both), and PE gets them as one batch (`Db.putKvs`,
    `Dag.putKvs`).
  * (J) Before the batch the touch makes dirty the index nodes on the
    paths of the copies' keys and the row's (`Db.touchPaths`,
    `Plan.touchKeys`). After the batch the step's charge is written
    into the row's value (`Db.chargeStep`, `Plan.charge`).
  * (L) In `lean/`: the trace's `OP C` (a copy) is a put for the
    contract's parsers (Contract/Trace.lean, Contract/Complete.lean)
    and for the tree checker (Check/Tree.lean), whose C-T5 and C-T9
    take the step's touch keys (`stepTouchKeys`); `StepTx` and
    `MaintenanceOK` (ReclaimSteps.lean, ReclaimValues.lean) belong to
    the audit's part on reclaim. The model of PE did not change, and
    did not need to: the record's operations are one transaction with
    distinct keys.
* **The record's room by a check** (cdd3a541, 2026-11-27). (J) An
  action alone is admitted within 7/8 of the record limit
  (`StoredTrans.actionDirtyLimit`, `Db.checkDirtyNodes`; 15/16 until
  then). The record, its action's KVs and its plan's together, is
  counted within 15/16 (`StoredTrans.dirtyLimit`, `Db.recordDirtyFits`)
  and the plan gets a smaller step if it does not fit (`Reclaim.plan`).
  Before the append `Db.checkTakeable` fails the database, with nothing
  written, if no later record could take the record's got-dirty set.
* **L9** (0c9d95c3, 2026-11-28; Frans, 2026-11-28, 031-06, section 8,
  O1). (J) `Db.MAX_OWN_KEY_BYTES` = 1,024 bytes, 147 segments, for one
  of BergDB's own keys; until then L3 alone, 8,193 segments. Not
  checked at reclaim's copies. (L) `Limits.release.maxSegs` is 147
  (lean/SIS/Tree/Bound.lean).
* **028-72** (860206f7 and 2ca7b632, 2026-11-28). (L) The tree
  checker's limit formula, `Params.nodesALevel` and with it
  `Limits.dirtyNodes`, is restated from Java's count on the worst path;
  the theorems `worstPathCovered8` to `62` and `actionFits8` to `62`
  are new, and `releaseFits8` to `62` are proved again with the new
  formula (by `decide +kernel`). (J) A unit test,
  `DagTester.testDirtyNodeBoundOfTheWorstPath`.
* **028-19** (100d0c9b and c01ac655, 2026-11-24) and **028-46**
  (5f8395e7): (J) `PeWriter.java`, 255 lines changed: the short way and
  an inner node's routing read the live klongs from work arrays without
  making the live list, one operation takes the short way without a
  sort, `SEARCH_ROUTE` is 4 (16 before); a counter of joins by height.
* **028-44** (55daafa3), **028-45** (ace0a1bb), **028-50** (33193b20),
  all 2026-11-24, after the tag; 030-26 has them since that day.
* **Record format 9** (26409223, 2026-11-27) and **the kept times and
  ordinals removed** (70f45c17, 2026-11-28; 031-06, Q4).
* **R7** of 010-04 (c34eae29, 0a804649, 2026-11-30): the code of a
  transaction is conservative and limited; the user app e5 no longer
  calls `maintain()` inside an `rw()` action.
* **028-74** (1a136a9c, 2026-11-28): the limit of `currentTime()`
  across restarts, stated in the Javadoc; no change of behaviour.

**Unchanged since the tag** (G):

* every file of `lean/contract/` but Axioms.lean, Contract/Trace.lean,
  Contract/Complete.lean, Contract/ReclaimSteps.lean,
  Contract/ReclaimValues.lean, their two examples, ContractCheck.lean,
  faults.sh and statements.pin. So Contract/PeWriter.lean,
  PeStatement.lean, DirtyBound.lean, DirtyBoundStatement.lean,
  Shape.lean, the Theorems files and every file of Contract/Proof are
  as the release had them;
* lean/SIS/Tree/Pe.lean (the tree checker's copy of PE) and
  `lean/pecmp/`;
* the definition `dirtyNodeBound` of lean/SIS/Tree/Bound.lean (the
  file's diff begins after it);
* `Dag.dirtyNodeBound` and its helpers (Dag.java's diff is one counter
  for tests), the Dag's readers (KeyNode, TopDs, GetMany, Keys, Klong),
  and TransCheck.java.


# 2. The pinned statements

* (G) statements.pin changed in two commits since the tag: 55daafa3
  (028-44: ContractCheck.lean's line) and 6dd13845 (031-06: Axioms.lean,
  Contract/Complete.lean, ReclaimSteps.lean, ReclaimValues.lean and
  Trace.lean). 144 files, as before; all have their pinned hashes today
  (pins.sh, run).
* **No statement of this part changed.** The theorems of the writer,
  the reads, the acceptance and the dirty-node bound, and the
  definitions under them, are in unchanged files. What changed for this
  part is the parser: a trace's `OP C` is a put (Trace.lean,
  Complete.lean), so the trace that `contractVerdict_sound` speaks of
  takes a copy as a put, as Java's writer does.
* (L) Axioms.lean: 254 theorems, as before (counted). Out:
  `StepTx.put_value`, `StepTx.no_delete`, `StepTx.preserves_users`,
  `CutsMeetMaintenanceSteps.cutsMeetSteps`,
  `ValuesExample.extra_put_rejected`, `extra_delete_rejected`. In:
  `applyOps_drop_copies`, `record_preserves_users`,
  `ValuesExample.unmet_copy_rejected`, `delete_copy_rejected`,
  `unwritten_rejected`, `mixed_step`.
* **The decisions' records.** 028-44: registered at Frans's word on
  2026-11-24 (3bcec8f5; 006-33) (I). 031-06's change of `StepTx` and of
  `MaintenanceOK`: Frans decided A1 as (e) on 2026-11-27 (031-06,
  section 8), and the landing's step 1 names "the contract's `StepTx`"
  (section 9); landing.md, step 1, states the old and the new
  statement. No line records Frans's word on the changed statement
  itself, and neither 030's readme nor 030-26 names the change
  (finding K2-7; the statement belongs to the part on reclaim).
* **The same commit.** 8837f4b3 changed five pinned files without
  statements.pin; 6dd13845, eight minutes later on the same branch, has
  the pin. Both came to `main` in the one merge 5b88cc80, so no commit
  of `main`'s first-parent line has a pinned file off its hash (from
  the history; pins.sh was not run at each commit). 030-26, 3.2, says
  "in the same commit" (finding K3-4).


# 3. Verdicts: 030-26

## 3.1 Section 1, the claim

1. **"Each is proved in Lean, for a model of BergDB"; the writer and
   the reads.** Holds as stated. Sections 3.2 to 3.4 below.
2. **"The claim is for the code on `main` since 2026-11-19 (record
   format 8)."** Holds, the text is stale. (J) The record format
   (`StoredTrans.RECORD_FORMAT`) is 9 since 26409223 (2026-11-27), and
   a start refuses format 8. The writer is the same PE; the record of
   a commit is not what it was (item 3).
3. **"Every transaction is applied whole: the database after it holds
   the contents before it with exactly the transaction's puts and
   deletes."** Holds, the text is stale. The theorem's transaction is
   the record's operations, and for them the sentence is proved as
   before (`pe_meetsTop_start`, clause 2). Since 031-06 the record of a
   user's commit also holds reclaim's copies, row and table, when a
   retain duration is set: the row's and the table's keys, under
   `/#i/dreclaim/`, change in the user's transaction, at its time. That
   the user's keys change by exactly the action's operations now needs
   two more things: proved, `record_preserves_users` (L,
   Contract/ReclaimValues.lean; in Axioms.lean): with one operation a
   key and copies that put the values their keys hold, the user keys
   after the record are as after its operations at user keys without
   the copies; tested, that the record's operations that are not copies
   are the action as submitted and puts under reclaim's prefix, and
   that the copies put the values read (C-STEP's STEP-action and
   STEP-values; (N) `level3.sh`: 23,087 records checked against their
   actions, 14,051 copies checked with the value read, 0 fail).

## 3.2 Section 2.1, the writer

4. **PE meets the contract at every transaction
   (`Contract.PE.pe_meetsTop_start`), clauses 1 to 3.** Holds as
   stated. (L) The theorem is in Contract/Proof/PeTx.lean and in
   Axioms.lean; its files are unchanged (G).
5. **"At most M entries in a node (the node size, 30 in Java)."** Holds
   as stated. (J) DbBuilder: 30 for every database a user makes;
   `Dag`'s thresholds unchanged (G).
6. **"Java's writer is PE" as far as this section says it; the changes
   of 028-19.** Holds as stated; tested, as item 1 of section 5 says.
   (J) Read: the changes compute the same decisions from the same
   counts (`shortLeaf`'s early return is implied by its size test; the
   one-operation short way reports the path from the leaf up, the order
   of the sort it leaves out; `routeByLive` is `route` over the work
   arrays). That reading is no proof. (N) The tree checker, node for
   node, and `pecmp`: 0 failures, 0 differ, on the small, drain and
   reclaim sets and on the day's seeds. (I) 028-19: LEVEL 2 OK and
   StreamDigest identical at its landing.
7. **PE accepts every transaction whose keys the tree can hold
   (`pe_accepts`), refuses a put of a key it cannot hold
   (`pe_refuses`); at G = 8,192 and H = 126, every transaction of at
   most 2^20 operations on a tree of fewer than 2^63 nodes that meets
   the fill rules (`pe_accepts_java`).** Holds as stated. (L)
   Contract/Proof/PeAccept.lean and DnbRoom.lean: the premises are
   node sizes 8, 14, 30 and 62, `Inv`, `FillOk b 126`, fewer than 2^63
   nodes, at most 2^20 operations, the puts' keys `keyOk` (at most
   8,193 segments); unchanged files.
8. **"Java admits at most 500 operations a user transaction."** Holds,
   the text is stale. (J) `Db.MAX_OPERATIONS` = 500 is the action's
   limit (L1). The transaction that the writer gets is the record's:
   the action's operations and the plan's. A commit's step scans at
   most 128 KiB (`Reclaim.MAX_COMMIT_STEP_SIZE`), a part's 16 kB, and
   each KV it copies counts at least 108 bytes of that
   (`Reclaim.planStep`: 8 a segment and 100), so a record has at most
   about 500 + 1,215 + 2 operations: far under 2^20. The keys: a
   user's at most 16 segments (L2), one of BergDB's own at most 147
   (L9), a copy of an own key that a stream written before L9 holds at
   most 8,193 (L3): all within `keyOk`. So the premise of
   `pe_accepts_java` is met as before; the page does not say that the
   record holds more than the action.
9. **The fill rules (`FillOk`) are checked on Java's tree after every
   traced transaction by both checkers; the contract checker fails a
   trace with a fault since 028-44.** Holds as stated. (L)
   ContractCheck.lean: `c.shape != 0` fails the trace. (N) No shape
   fault: CONTRACT OK on every set.
10. **"Java's PE itself refuses nothing; its one guard, a descent of
    more than 1,000 nodes in one segment tree."** Holds as stated. (J)
    `PeWriter.MAX_DEPTH` = 1000. New failures after the go point since
    031-06 are `Db`'s, not PE's: `Db.merge`'s `Bug` and
    `Db.checkTakeable`'s (item 17).

## 3.3 Section 2.2, reads, and 2.6

11. **`get_right`, `scan_right`, `jget_right`, `jscan_right`; scans
    forward or backward, a limit, an end key when forward; "Java
    refuses a backward scan with an end key".** Holds as stated. (L)
    Contract/Theorems.lean, TheoremsTop.lean; unchanged. (J) The
    refusal is in `Db` (the scan's check), `Dag` and `GetMany`; the
    Dag's readers are unchanged (G). (N) Java's answers: R1 0, C-T4 0
    on every set. A copy is a put of the value the key holds, so a read
    of a user's key is the same with it; the row and the table are
    under reclaim's prefix (item 3).
12. **2.6: `Cfg.Ok` as Java's; distinct keys within a transaction
    (Java's writer gets one operation per key); fewer than 2^48 − 1
    transactions, a premise that Java does not check.** Holds as
    stated. (J) `Db.merge` keeps one KV a key in a record that carries
    maintenance. (L, I) C-STEP's STEP-action checks distinct keys in
    every record since 97954827. (J) Java still bounds the top nodes'
    ordinals, not the transactions: since 70f45c17 every action is
    refused at `TopNode.MAX_TOP_NODE_ID_VALUE`; the margin of 1,024 is
    gone. A part of `maintain()` is a transaction of the history, with
    its own time.

## 3.4 Section 2.7, the dirty-node bound

13. **Proved, for transactions of puts
    (`pe_dirtyNodeBound_puts`); of puts and deletes that join no nodes
    (`pe_dirtyNodeBound_noJoins`, `_noJoins_hist`); through the joins
    of leaves and of the inner nodes just above them
    (`pe_dirtyNodeBound_twoJoinLevels`), and after every history from
    the empty tree with no fill premise
    (`pe_dirtyNodeBound_twoJoinLevels_history`).** Holds as stated.
    (L) All in Contract/Proof/DnbMain.lean and in Axioms.lean; the
    statement is `keyWrites o.ws ≤ dirtyNodeBound b s t (opsKd ops)`
    with the premises the page names (node size at least 8, `Inv`,
    `FillOk` or a history, `keyOk`, `NoHigherJoins`); unchanged files.
14. **"Java's count is modelled in Lean function for function
    (Contract/DirtyBound.lean); that the model is Java's rests on
    reading the two side by side."** Holds as stated. Neither side
    changed since the tag (G): `Dag.dirtyNodeBound` with its helpers,
    Contract/DirtyBound.lean (pinned), and the tree checker's copy.
    L9 and 028-72 changed neither.
15. **"Its terms for deletes are large (four nodes a level of a
    delete's path, and eight more)."** Holds as stated. (J)
    `mergeLevels += depth + 1 + 2`, `count += 4 * mergeLevels`.
16. **The key nodes that a record's got-dirty set holds are at most
    Java's count** (what the section's first sentence and G9's title
    promise of the theorems). **Not covered since 031-06** (00dfd02d,
    2026-11-27) for a record that carries a step. The theorems bound
    `keyWrites`, the key nodes PE writes. (J) In a record with a step
    the touch first makes dirty every node on the paths of the copies
    and the row, and `Db.endOfTrans` keeps in the got-dirty set the
    touched nodes that the batch then replaces ("but those that its
    touch made dirty"): a later record takes them with PE's nodes. Until
    031-06 a touch was in reclaim's own records only, which the
    admission did not count and 2.7 did not speak of; now it is in a
    user's commit. No theorem counts those nodes; C-T8 does not
    (`markedKeyNodes` walks the tree after the transaction, where a
    replaced node is not); `DbTesterDirtyCount` does not (its marks are
    "less those it replaces", and it runs no step). By reading, Java's
    count has a term for them: it counts every node walked once
    (`walked.size()`) and a replaced node's parts on top. That is an
    argument made here, not proved and not tested on purpose. What is
    tested is the consequence at lowered record limits:
    `ReclaimRoomTester`'s sustained runs assert every record's set
    within `takeRoom()` (f-tests). Finding K1-1.
17. **"Before a transaction's go point, Java counts the index nodes it
    can make dirty or create (`Dag.dirtyNodeBound`) and refuses the
    transaction if those nodes, each at its largest, could take its
    record past the record limit; after the go point a failure would
    fail the database."** Holds, the text is stale. (J) Since cdd3a541:
    the action alone is refused over 7/8 of the record limit
    (`Db.checkDirtyNodes`, `StoredTrans.actionDirtyLimit`); the record,
    action and plan together, is counted within 15/16
    (`Db.recordDirtyFits`), and a record that does not fit is not
    refused: its step is planned again with its first KV to copy, and
    in a commit left out if that does not fit either (`Reclaim.plan`).
    A part of `maintain()` keeps its first KV whatever the count. After
    the go point `Db.checkTakeable` fails the database, nothing
    written, if the record's got-dirty set is over `takeRoom()`: a
    failure made on purpose, with a test of its own
    (`ReclaimRoomTester.testUntakeableRecordFails`).
18. **"Java's admission check counts otherwise in three cases, whose
    link to the theorems is argued, not proved"** (the cheap estimate;
    a key transformation, counted after it since 028-50; a value
    transformation walked as both). Holds, the text is stale: the three
    are as stated ((J) `Db.countDirtyNodes`: 3 and 20 a level,
    `checkDirtyNodesAfterKeyTransformations`, the walk as a put and a
    delete), and 031-06 adds four, the first three argued in the
    code's comments and in 031-06, section 3, none tested on purpose:
    * the record is counted by a cheap estimate of its own (3 a level
      for each KV of the plan, 20 for the action's deletes) and walked
      only where that is over 15/16 (`Db.recordDirtyFits`);
    * a plan without a step (the table after a begin, the safe
      positions or a cut's decision) is not counted with the action:
      `Reclaim.plan` calls `recordDirtyFits` only for a plan with a
      step. The sixteenth between 7/8 and 15/16 is its room;
    * a part's step of one KV is not counted to a refusal (item 17).
    And one about the walk: (J) `recordDirtyFits` hands
    `Dag.dirtyNodeBound` the action's keys and then the plan's, not
    merged in key order, where the theorems take the count of the
    operations in the transaction's order. The count is made of sums
    and maxima over the nodes walked and of groups in hash maps, the
    same number in any order of the keys: read here, not proved.
19. **"Since 2026-11-24 a unit test checks the three on purpose
    (`DbTesterDirtyCount`, 028-45) ... counted 579 by the estimate and
    153 by the count."** Holds as stated, the figures not derived
    again. (J) The three tests exist and are in `bergdb.core.Pack`;
    (N) the unit tests passed (1,786 tests).

## 3.5 Sections 3, 4 and 6, as far as they speak of this part

20. **3.1: "209 files, about 68,000 lines; the gate checks 254
    theorems"; 3.2: "(144 files)".** Holds as stated. Counted: 209
    `.lean` files of `lean/contract/` with 67,701 lines, 254 `#print
    axioms` lines, 144 pinned files.
21. **3.2: "A change to one must change that file in the same
    commit"; "`pins.sh` checks the hashes every night (`level2.sh`,
    step 0)".** The second holds as stated ((S) level2.sh, step 0; (N)
    144 files have their pinned hashes). The first: section 2 above,
    finding K3-4.
22. **3.2, "Not vacuous": `Contract.PE.Example.meetsTop`.** Holds as
    stated. (L) In Axioms.lean; its files unchanged.
23. **3.3: the facts that carry the theorems to Java are tested on
    traces; "that the contract checker's pass means the contract holds
    is proved (`contractVerdict_sound`)".** Holds as stated. (L)
    Contract/Verdict.lean, unchanged; the parser under it reads `OP C`
    as a put, pinned.
24. **4: "Java's commit-time check is partial" (`TransCheck`).** Holds
    as stated. (G) TransCheck.java is unchanged. (J) `Db.putKvs` gives
    it the record's merged KVs, after the step's charge. (S) On by
    `-Dtranscheck=1` in before-commit.sh's unit tests, unit.sh and
    stress/transcheck.sh (night.sh, step 2b; (N) TRANSCHECK OK).
25. **4: "That PE accepts every transaction that Java admits is proved
    given the writer's fill rules ...; a transaction that the model
    refuses on a trace fails the tree checker."** Holds as stated
    (item 7; (N) "C-T7 model errors: 0 failures").
26. **4: "No cost, time or memory statement is proved, but the bound
    on a transaction's index nodes (2.7 ...)."** Holds as stated, with
    item 16's gap. The new theorems of lean/SIS/Tree/Bound.lean
    (028-72) are not such a statement and the page claims nothing from
    them: they are arithmetic on a formula (`Limits.dirtyNodes`), in a
    file that is not pinned and outside the gate's 254; `lake build` in
    `lean/` checks them. Proved there: on the worst path the formula
    covers Java's count of one delete or one value transformation of
    any length (`worstPathCovered8` to `62`), and by the formula a
    transaction within L1 to L5 and L9 fits the action's 7/8
    (`actionFits8` to `62`). Assumed there, and said so in the file:
    that the path is the worst tree and that a transaction's count is
    at most the sum of its operations' (028-72's argument), and H from
    V1 (TP30). TP26 as a whole stays stated, not proved; C-T8 checks it
    on every traced transaction, with the transaction's own sizes as
    its limits.
27. **6: "A change to the writer or to reclaim ... is made in the
    model too"; "This page states the claim as of 2026-11-23".** Holds,
    the text is stale. The model was changed with 031-06 where it had
    to be (section 1). The page was not: 030's rule "030-26 stays
    true" asks for its update in the same change, and its last edit is
    of 2026-11-24 (G). Finding K2-5.

## 3.6 Section 5, the tested assumptions

28. **Item 1, the tree checker compares Java's writes with the model's
    PE, node for node, on the small, drain and reclaim sets
    (`level2.sh`, and the day's seeds in `night.sh`).** Holds as
    stated. (S) level2.sh, step 8; night.sh, step 12b. (N) 195 traces
    of the fixed sets and 195 of the day's, 0 failures. It reaches the
    new code: the reclaim set's steps ride in commits' records (r-del-1:
    "16 steps (16 in commits)"; 296 touches in the set), with their
    copies as `OP C`.
29. **Item 1, the contract checker after every traced transaction
    (`level2.sh`; the medium set, the day's seeds and the user apps'
    workloads in `night.sh`; `apptraces.sh` in `week.sh`).** Holds as
    stated. (S) level2.sh, step 8b (small, drain); night.sh, steps 11b,
    11d and 12b; week.sh, step 9. (N) All CONTRACT OK. Where it reaches
    a copy: finding K3-3.
30. **Item 1, `TransCheck` in the unit tests (`before-commit.sh`), the
    f-tests (`night.sh`) and parts of `week.sh`.** Holds as stated
    (item 24; (S) week.sh's header; its run not looked at).
31. **Item 1, `pecmp` (`level2.sh`, step 8c; the day's seeds); the copy
    pinned, its hash checked every night (step 0).** Holds as stated.
    (S, N) 0 differ on 195 and 195 traces and on the medium set.
32. **Item 7, "The trace's operations are the user's transaction,
    after the key and value transformations."** Holds, the text is
    stale. (I, L) Since 8837f4b3 a trace's OP lines are the record's
    operations, the action's and the maintenance's; the action as
    submitted is in the ACT lines of a trace made with `steps=1`
    (027-02, section 4). The check that ties the two, C-STEP's
    STEP-action, is not named in 030-26 or 030-38. It runs: (S)
    level3.sh, the reclaim and crash sets, and apptraces.sh; (N) 0 of
    23,127 and 0 of 5,593 transactions fail.
33. **Item 8, a refused transaction changes nothing: `DbTesterLimits`,
    `DbTesterDelete.testRefusedTransUnchanged`,
    `DbTesterRestart.testEndOfOrdinals` (`before-commit.sh`).** Holds
    as stated for the tests named: (J) they exist and are in
    `bergdb.core.Pack`; `testEndOfOrdinals` now covers every action at
    the bound. L9's three refusals are tested
    (`DbTesterLimits.testOwnKeyBytes`). The refusal at a stop during
    the plan (`Db.planMaintenance`, `giveBack`): cannot tell which test
    in the scripts covers it; not looked for.
34. **Item 14, C-T8 on every traced transaction of the tree sets;
    `DagTester.testDirtyNodeBoundOfPe` at node sizes 8, 14, 30 and 62,
    with a join at height two or more; `DbTesterDirtyCount`'s three
    tests.** Holds as stated. (L) Check/Tree.lean, C-T8. (J) The tests
    exist, in the packs. (N) "C-T8 bound: 0 failures" in all 390 tree
    logs. C-T8 takes a record's copies as puts, so it checks the
    theorem's count on records with a step; what it does not reach is
    finding K3-1.


# 4. Verdicts: 030-38

030-38 is the record of release 2026.6 (status done, 2026-11-24: "Later
releases get their own list"). The verdicts say whether each guarantee
holds of `main`, and what a list for 2026.7 would say otherwise. No
edit of 030-38 is proposed.

35. **G1, every transaction is applied whole.** Holds, the text is
    stale: item 3. A list for 2026.7 names `record_preserves_users`
    and STEP-action beside `pe_meetsTop_start`, and says that the
    record of a commit also writes reclaim's keys.
36. **G2, reads at the latest time and at every earlier time.** Holds
    as stated: item 11.
37. **G8, every transaction BergDB admits is one the proved writer
    accepts.** The proved part holds as stated (item 7). The text is
    stale in three places: "(at most 500 operations, keys of at most
    111 bytes)" is the action's, and the writer's transaction is the
    record's (item 8); BergDB's own keys have L9; "the contract
    checker ... reports the count apart, without failing on it" is
    superseded by 028-44 (item 9).
38. **G9, an admitted transaction's index nodes fit the count Java
    checks.** The proved bullets hold as stated (item 13). Not covered
    since 031-06 for a record that carries a step (item 16). The text
    is stale: the first sentence (item 17); "a key with a key
    transformation is counted only by that estimate" and "not tested
    on purpose" are superseded by 028-50 and 028-45; four more argued
    links (item 18).
39. **G10, the same for joins of inner nodes at height two and above,
    tested.** Holds; the text is stale since 028-46 (5f8395e7): the
    purpose-made deletes run at node size 62 too, and the test asserts
    a join at height two or more ("that these checks reach joins ... is
    not checked" no longer holds).
40. **G11, a refused transaction changes nothing.** Holds as stated
    for the tests named: item 33.
41. **Link 1, Java's writer is PE.** Holds as stated: items 6, 28 to
    31.
42. **Link 6, Java's readers are the model's.** Holds as stated: (N)
    R1 0 and C-T4 0 on every set; the LIVE lines' checks L1 and L2 0.
43. **Link 7, the trace's operations are the user's transaction.**
    Holds, the text is stale: item 32.
44. **Links 10 and 12, as far as the writer goes** (Java's records and
    dirty nodes are the model's; a trace's lines are Java's change).
    Holds as stated. (L) Since 8837f4b3 the tree model's touch is the
    paths of the step's copies and the row (C-T5), and the model's own
    run takes it (C-T9). (N) "C-T5 touch", "C-T9 run": 0 failures. The
    trace checker's step and the completeness checks were not read.


# 5. Findings

Counts: 44 verdicts. Holds as stated: 30. Holds, the text is stale:
11 (items 2, 3, 8, 17, 18, 27, 32, 35, 37, 39 and 43). Not covered: 2
(item 16, and with it G9, item 38, whose text is stale too). Holds in
part: 1 (item 21; K3-4). Cannot tell: one point, inside item 33.

## K1. No longer true of `main`, or on a model that no longer matches

**K1-1. The dirty-node bound does not cover the touch of a record that
carries a step** (item 16; 030-26, 2.7; G9). Since 031-06 (00dfd02d,
2026-11-27) the got-dirty set of a user's commit can hold key nodes
that are not PE's writes: the nodes that the step's touch made dirty
and the batch replaced (`Db.touchPaths`, `Db.endOfTrans`). The theorems
bound PE's writes (`keyWrites`), and neither C-T8 nor
`DbTesterDirtyCount` counts those nodes. No count is known to be
passed: by reading, `Dag.dirtyNodeBound` counts every walked node once
and its parts on top, and the traces are far under it (r-del-1: 3,778
key nodes marked against 23,209 counted, summed). The claim that is
not true as written is that the proof covers the index nodes of an
admitted transaction's record. Proposed:

* register a 028 entry: "the dirty-node bound and the touch of a
  record with a step";
* a test first, small: C-T8 adds to the marked key nodes the nodes of
  the TOUCH line that are not in the tree after the transaction (about
  ten lines of Check/Tree.lean, and a fault case); and a unit test
  beside `DbTesterDirtyCount` that runs commits with a step and
  compares the record's got-dirty key nodes with `recordDirtyFits`'s
  walk;
* then, if wanted, the statement: a theorem that `keyWrites` and the
  nodes of the touched paths that PE replaces are together at most
  `dirtyNodeBound`. A model change: PE's output would need the
  replaced nodes, or the count's term for walked nodes shown apart; a
  new lemma over `dirtyNodeBound_eq_sb`, not a rewrite. A statement of
  the gate: Frans's word;
* until then 030-26, 2.7, says: proved for the key nodes PE writes; a
  record with a step also keeps the touched nodes that PE replaces,
  which the count covers by argument and the tests of
  `ReclaimRoomTester` by their consequence.

## K2. True in substance, the text stale

**K2-1. "Exactly the transaction's puts and deletes"** (items 3, 35;
030-26, section 1 and 2.1; G1). Edit of 030-26: in section 2's words,
"the stream: one record per action, with the nodes it wrote", and a
transaction of the model is a record's operations; in section 1, the
user's bullet says that the record of a commit may also hold reclaim's
copies, row and table, that the copies change no value
(`record_preserves_users`, `applyOps_drop_copies`, proved) and that
the rest of the record is the action (STEP-action, tested), with a
pointer to 2.5.

**K2-2. The admission's sentence in 2.7** (items 17, 18, 38). Edit of
030-26, 2.7: the action within 7/8, the record within 15/16 by
`Db.recordDirtyFits` with a smaller step in place of a refusal, a
part's first KV, `Db.checkTakeable`'s failure on purpose; and the
four new argued cases beside the three it lists. A sentence for
028-72: what `worstPathCovered` and `actionFits` prove and what they
assume, outside the gate (item 26).

**K2-3. "Java admits at most 500 operations a user transaction"**
(items 8, 37; 030-26, 2.1; G8). Edit: the writer's transaction is the
record's, the action's at most 500 operations and the maintenance's,
about 1,200 copies at most by the step's size, far under 2^20; the
keys within 8,193 segments by L2, L9 and, for a copy of an older own
key, L3.

**K2-4. Item 7 and link 7** (items 32, 43). Edit of 030-26, section 5,
item 7: the trace's OP lines are the record's operations; the action
as submitted is the ACT lines; STEP-action (`level3.sh`,
`apptraces.sh`) checks the one against the other, with the copy marks.
Item 1 can say that a copy is a put for the tree checker, the contract
checker and `pecmp`.

**K2-5. The page's date and format** (items 2, 27). 030-26 says
"describes `main` as of 2026-11-23", "record format 8", "at least
until release 2026.6". Edit: record format 9 since 2026-11-27; the
date of the new state; section 7's history with 031-06; and whether
"kept up to date" holds for 2026.7 (030's rule says "at least until
release 2026.6": Frans's to extend).

**K2-6. 030-38's lines that `main` has passed** (items 37 to 39): the
contract checker's shape faults (028-44), the key transformation's
count and its test (028-45, 028-50), the joins' heights and node size
62 (028-46), and K2-1 to K2-4. No edit of 030-38, a record; they are
the differences for 2026.7's list, to be written with K1-1's outcome.

**K2-7. The record of the changed statement** (section 2; shared with
the part on reclaim). 031-06's change of `StepTx` and `MaintenanceOK`
is described in 031-06's landing.md, step 1, under Frans's decision
of A1; 030's readme and 030-26 do not name it. Proposed: a dated line
in 030's readme (the map and "Days") that names the statements
changed, the commit 6dd13845 and the decision it rests on; Frans
confirms the statement there.

**K2-8. Two limits not on the page** (items 11, 12). Proposed
additions to 030-26, section 4: 028-74 (a time that `currentTime()`
gave holds for its session; after a restart with a clock that stands
still or was set back, a transaction can take a time at or before it:
G2's "the first t transactions" is by the transactions' times); and
R7 of 010-04 (the code of a transaction is the application's, outside
the model, as the Pub layer is).

## K3. A check that does not run as stated or reach the new code

* **K3-1.** No check made on purpose compares the count of a record
  with a step (`Db.recordDirtyFits`: its cheap estimate, its walk)
  with what the record marks, nor covers a plan without a step or a
  part's first KV (items 16, 18). C-T8 checks the walk's count against
  PE's marks on such records; `ReclaimRoomTester` checks the sets
  against `takeRoom()`. Action: K1-1's two tests cover it.
* **K3-2.** No trace has a key of more than five segments
  (TraceExport: `long=1` two segments, `long=2` one to five), so no
  trace checker sees a key near L2's 16 or L9's 147; such keys are in
  unit tests only (`DbTesterLimits.testOwnKeyBytes`,
  `DbTesterLongKeys`, `ReclaimRoomTester.testLongKeyCopiedByAStep`,
  `DagTester`), with `TransCheck`, which is partial. As before L9.
  Whether the app traces hold longer index entries was not checked.
  Action: one configuration of the tree sets with keys of 16 and of
  147 segments (a 028 entry).
* **K3-3.** `level2.sh` alone runs the contract checker on the small
  and drain sets, which hold no copy ((N) "0 touched"); it meets
  copies only in `night.sh` (the medium set, 7,132 touched; the day's
  reclaim seeds; the app traces). The tree checker and `pecmp` meet
  them in `level2.sh`. 030-26 states where each runs correctly.
  Action, if the contract checker is wanted in a change's own gate:
  add `reclaim` to step 8b's sets (about 15 s by the night's log).
* **K3-4.** The pin's rule "in the same commit" was not kept inside
  031-06's branch (8837f4b3, then 6dd13845); the merge kept it for
  `main`. Action: none in the code; 030-26, 3.2, can say "in the same
  change".


# 6. What was not checked

* The gate (`lean/contract/gate.sh`) and every build: made apart.
* The proofs: only the statements and their premises were read.
* Reclaim's statements and C-STEP (`StepTx`, `MaintenanceOK`,
  Check/Steps.lean) beyond what G1 needs: the part on reclaim.
* `Db`'s read calls and the cache's handles line by line: Db.java
  changed by 2,249 lines; read were the writer's path, the admission,
  the limits and the plan's call. The Dag's readers are unchanged.
* `Reclaim.planStep` beyond its size count; `TransSeq.take` and the
  set's room; the serializer's cap.
* That the exporter's hash of the row's value is taken after the
  charge; the trace checker's step (link 10) and the completeness
  checks (link 12).
* `week.sh`'s runs; the tests' bodies beyond their headers; no test
  was run.
* Section 4's figures of the app traces ("the first 60 to 800 of each
  database"): the night's replays have 5 to 304 user transactions a
  trace; not followed up.
* Which test covers a stop during the plan (item 33).
* The 56 commits after the night's commit, beyond the diff of `dag`
  and `core` without comments.
