# 030-41, part 1. Reclaim and maintain

Written 2026-11-30. An audit, one of four parts of 030-41 ("keep it
true"): no file of `java/` or `lean/`, no statement, and neither 030-26
nor 030-38 is changed by it. Its proposals are in section 4.

What was audited: what 030-26 and 030-38 say of reclaim, against `main`
at d2cdada7 (2026-11-30): 030-26, sections 2.5 and 2.6, with what
sections 1, 3, 4, 5 and 6 say of reclaim; 030-38, G6, G7, the reclaim
part of G12 and G14, links 11 and 13 and section 4, item 9. They
describe `main` of 2026-11-23, the code of release 2026.6 (the tag
`release-2026.6`, 32973c8a). Neither page has changed since 2026-11-24
(030-26: 33193b20; 030-38: 4a15cab4). Since the tag, 93 commits changed
`java/src`, and 18 files of `lean/` changed.

The result in short. No claim of the two pages about reclaim is false
of `main` in substance: the model of reclaim's steps was changed with
Java on 2026-11-27 (6dd13845), its theorems are stated for the new
model, with GATE OK in that commit's message, and the step check
C-STEP was changed with it (8837f4b3) and runs every night. 028-89
(2026-11-30) changed no file of `lean/`, and that is right: what it
changes is free in the model (section 2, C8).
But 030-26 was not brought up to date with the change of 2026-11-27,
as 030's rule "030-26 stays true" asks: ten of its and 030-38's
statements describe the model, the premises and the check of release
2026.6, not those of `main`.


## 1. How it was audited

By reading, with git and grep. No level script, no night run and no
build of the contract package was run; the gate
(`lean/contract/gate.sh`) is run apart, by 030-41.

Each fact below carries its source:

- [J] read in the Java code at d2cdada7;
- [L] read in a Lean file at d2cdada7;
- [S] read in a script at d2cdada7;
- [G] from `git log` or `git diff` of `release-2026.6..d2cdada7`;
- [R] read in a run's report: the night run 2026-11-30-1140, on
  f736274b, NIGHT OK, with its logs; the week run 2026-11-29-1913, on
  d6d7ad69, WEEK OK;
- [I] taken from an item, not checked further.

The night's commit, f736274b, holds 028-89's code (7817c198) and its
review's tests (ff76bc5b). From it to d2cdada7 no file of `lean/` and no
script of `java/` changed, and of `Reclaim.java`, `Db.java`,
`TransSeq.java` and `Maintenance.java` only comments and the unit test
`testWarmupBeforeTheLock` (028-93) [G]. So the night's results are
results for the algorithms of d2cdada7.

The words proved, reduced and tested are 006-26's.


## 2. The changes, each against the model

The model of reclaim that the theorems speak of is in
`lean/contract/Contract/ReclaimSteps.lean` (the steps, `StepsOK`),
`ReclaimValues.lean` (the copies, `MaintenanceOK`), `ReclaimScheme.lean`
(RC1 to RC4) and `lean/SIS/` (the stream, the policies, the cut). The
question for each change: is every step that Java can take a step of
the model, with the model's preconditions?

**C1. `maintain(int budget)` and its parts M1 to M6** (031-04; on `main`
with the port 00dfd02d, 2026-11-27; 027-13, section 1.10). A part is an
empty internal transaction with one record (`Db.maintainPart`,
`Db.executeLocked`), which carries the first of M1 to M6 that is due
(`Reclaim.planPart`) [J]. In the model each part's record is a
transaction of the history:

- M1, a pass begins: the record puts the table, with a new row of
  pStart = L0, tStart = the time of the state at L0, pCut = pStart and
  E = `lastKeyAt(lastTime)` [J]. In the model an iteration has its cut
  c, its start t0 and its steps, and `StepsOK` asks of c and t0 only
  `it.c ≤ it.t0 + 1`, the first step after transaction t0, and E the
  greatest key live after t0 (`endKey`) [L]. A pass is c = t0 + 1. When
  an iteration begins is not in the model: any t0 is allowed.
- M2, a step of MAX_STEP: a step of the model with another stop rule;
  the model quantifies over the stop rules (`StopRule`, `scanWalk`) [L].
- M3, the safe positions; M5, the table with spaces after its text: puts
  of the table's key, transactions between the steps, of which the model
  asks nothing [L].
- M4, the table with a take to a position: the take is the model's
  startup pos policy, `Algo.policy`, which may be any function, clamped
  to s(i - 1) ≤ s(i) < i [L]; the trace checker takes Java's choice
  from the trace (`algoOf`) [L].
- M6, the cut: RC1 and RC4 are premises at each cut (`CutsMeetSteps`)
  [L]; Java's two waits are still `planSafe` (the startup pos at or
  after pEnd) and `cutRow` (the startup pos at or after pSafe) [J], and
  fa := tEnd, fp := pCut in `applyCut` [J].

Verdict: inside the model. No change of `lean/` was needed for the
parts themselves.

**C2. One record an action** (031-06; the port 00dfd02d, 2026-11-27).
Until then a step was an internal transaction of its own; now it rides
in the record of a commit or of a part, beside the action's operations,
and a copy at a key that the action writes is left out
(`Reclaim.planStep`, `writtenBy`; `Db.merge`, one KV a key, a `Bug`
otherwise) [J]. The model of 2026.6 did not allow that: its `StepTx`
asked that every operation of a step be its row or a put of an old KV
met with the value before (`StepOpOK`), and no delete. The model was
changed for it on 2026-11-27, 15:39 (6dd13845), one hour after the
port, with the gate's result in the commit (GATE OK, 254 theorems) [G]:

- `StepTx` (`ReclaimSteps.lean`) lost its fourth conjunct and its index
  j: every old KV met has its key among the record's operations, a put
  or a delete (`kv.1 ∈ ops.map Op.key`; it was `∈ putKeys ops`); the
  row is put; one operation a key [L]. A weaker premise, so
  `iterationOK_of_stepsOK` and `pe_reclaim_reads_steps` say more than
  before; of their proofs, `step_covers` changed in two lines [G].
- `MaintenanceOK` (`ReclaimValues.lean`) marks maintenance by operation
  (`Nat → Op → Bool`, Java's copy mark), not by transaction: every
  record has one operation a key, and every marked operation is a copy,
  a put of an old KV that a step's scan at that record met, with the
  value the key had before the record (`StepOpOK`, moved here). The
  reference `userTransactions` keeps, of each record, the operations
  outside reclaim's namespace that are not marked [L].
- New: `applyOps_drop_copies`, `record_preserves_users`. Gone:
  `StepTx.put_value`, `StepTx.no_delete`, `StepTx.preserves_users`,
  `CutsMeetMaintenanceSteps` (the top theorem takes `CutsMeetSteps`)
  [G].
- Five pinned files changed, with `statements.pin` in the same commit
  [G].

Java against the new model, read side by side: the scan is at the
latest state under the write lock, before the record (`g.lookupTime =
Long.MAX_VALUE`), after lastKey, up to E inclusive; a KV is old if its
value is stored before pCut; it stops before a KV (the value limit) or
after one (the size, the reserve, the record's room), or runs to the
end (`eod`); the copies are the old KVs met but those at the action's
keys; the row is always put, and replaces a copy at its key
(`finishPlan`) [J]. Each is a step of `StepsFrom` with a stop rule [L].
That the action's operation at a live key writes the key (a put or a
delete, never nothing) holds because the plan is made after the key and
value transformations (`Db.executeLocked`) [J]; the trace checker's
STEP-puts checks it at every old KV met [L].

Verdict: the model was changed with Java, and matches it.

**C3. The step's charge written into its record** (landing step 3,
96daa4bb, 2026-11-27). `Db.chargeStep` writes the number `rewritten`
over nineteen nines in the row's bytes and the table's, after the batch
and before the record's time becomes a lookup time (`putKvs`, before
`dbClock.transactionEnd()`) [J]. In the model a value is a token; the
row's value is what the record stores. `rewritten` decides only the
allowance, a stop rule. Inside the model.

**C4. The pace, MAX_COMMIT_STEP_SIZE, the reserve, the record's room**
(937839cc, 615fad10, cdd3a541; 2026-11-27). 131,072 bytes
(`StoredTrans.STEP_FIXED_ROOM / 2`), `DEFAULT_STEP_RESERVE` 4 MiB, and
the plan made again with one copy or, in a commit, with no step
(`Reclaim.plan`) [J]: each decides where a step stops or whether a
record carries one. Stop rules; a commit without a step is a
transaction between the steps. Inside the model.

**C5. The warm-up before the lock** (e9e93cbd, 2026-11-27).
`Reclaim.warmup` reads as a reader does, without the lock, and decides
nothing; the plan's scan under the lock does not depend on what is in
memory [J]. Reads are not in the history. Inside the model; that the
stream is the same with and without it is tested
(`testWarmupBeforeTheLock`, `before-commit.sh`) [J].

**C6. Landing step 4** (70f45c17, 2026-11-28): no times and top node
ordinals kept for reclaim; every action is refused at the bound
(`refuseIfTopOrdinalsUsed`) [J]. 030-26, 2.6, stays true: Java bounds
the top nodes' ordinals, not the number of transactions.

**C7. 028-66, option C** (e848c58f, 34d1a10f, 2026-11-27). When a cut
deletes is unchanged: `cutIfDurable` makes the pending cut once the
stream is durable past the record that stores the table
(`pendingCutDurableAt`) [J]. What it deletes: `FileStream.pretruncate`
takes off the files that end before the cut's position, never the last
file, and, since 028-66, the files before a gap that the open found,
which are before the first position [J]. The deletes are a batch with
one force of the directory [I: 027-13, section 1.7]. A start whose
stream begins after fp refuses (`StreamAfterCutException`, by its
Javadoc; `initFromDb` was not read in full) [J]. The
model's cut (`cutStream`) drops the records before c; a storage that
keeps more is the same to a reader. Inside the model; the power loss
between the deletes is G12's, tested (PowerLossTest, `level3.sh`,
step 7) [S][R].

**C8. 028-89** (7817c198, 2026-11-30): `Reclaim.java`, `TransSeq.java`,
`Db.java` and `DbStarter.java` changed; no file of `lean/` [G]. It
changes four things [G][J]:

- when M1 begins a pass: `passDue() && passTaken()`, the latter the
  startup pos at or after a, and D the last record only or the last
  record's take no longer shrinking D (`TransInfo.takenNodes`);
- M4's target while M1 waits: the stream's last record
  (`maintainTakeTarget`);
- how far a take goes: `TransSeq.takeTo` takes the transactions up to
  the first with index nodes whatever their size (`bytes > 0 &&` in
  place of `newSp != currentSp &&`);
- a count, `takenNodes`, set in `Db.store` and at a start.

None changes what a record of a step holds, what a copy is, E, pCut
against pStart, or the two waits. When a pass begins is the model's t0,
free (C1, M1). How far a take goes is `Algo.policy`, free (C1, M4);
Java's still-dirty test and marking, which the theorems fix
(`al.stillDirty = javaTest`, `al.mark = true`), are not touched [G]. So
it is right that `lean/` did not change. 028-89's entry does not say
so: it names its gates (BEFORE COMMIT OK, LEVEL 3 OK, G5) and not the
model [I].

**C9. 028-51** (68386bc6, 2026-11-24): M1 began an iteration also when
the next one's cut would release 400 kB. Replaced by 031-04's pass at
the port (2026-11-27) [I: 027-13, section 1.10]; `Reclaim.planPart` has
no such rule [J]. A begin rule, free in the model as M1 is.


## 3. Verdicts

### 3.1. 030-26

1. **Section 1**, reclaim among the core algorithms, and the user's
   guarantee "after reclaim has cut the front of the stream": **holds
   as stated.** `Contract.PE.pe_reclaim_reads_steps` and
   `Contract.PE.pe_reclaim_user_reads_steps` are in
   `lean/contract/Axioms.lean` (lines 198 and 208) [L].
2. **2.5, first paragraph**, "With a finite retain duration ... no
   theorem says that it stays within a bound": **holds as stated.**
3. **2.5, first paragraph**, "each step a small transaction that writes
   again the values written before the planned cut": **holds, the text
   is stale** since 00dfd02d (2026-11-27). A step is no transaction of
   its own: it rides in a commit's record or in a part's (C2).
4. **2.5, first paragraph**, "Then the part before the cut is deleted,
   and reads are possible from the first available time on": **holds
   as stated** (C7).
5. **2.5, second paragraph**, the theorem
   `Contract.PE.pe_reclaim_reads_steps` and its premises: **holds as
   stated.** Its signature at d2cdada7 has `cf.Ok`, `cf.topBase ≤
   2 ^ 62`, `txs.length < 2 ^ 48 - 1`, distinct keys, Java's still-dirty
   test and the marking, `PolicyCutOK`, `CutsMeetSteps` (the order of
   the cuts, `StepsOK`, the last step at most the first available time,
   RC4), the reads between cuts, `HoldsView` and `TopFrom` [L].
   `policyCutOK_of_blind` exists (`BridgePolicy.lean`), and the trace
   checker's policies read no stream (`algoOf`, `lean/Check/Steps.lean`)
   [L]. RC1 and RC4 are as on 2026-11-23: `ReclaimScheme.lean` has not
   changed since the tag [G]. Java's pSafe is since 031-06 the marking
   record's own position, L0 (`planSafe`) [J]; RC4 holds for it with v
   the record before the marking record: its startup pos is at or after
   pEnd, and the cut's record has its startup pos at or after pSafe,
   after v. Argued here; checked at every cut by C-CUT (`RC4-waits`).
6. **2.5, second paragraph**, "In the theorem's run the database starts
   again at every cut ... `SIS.T9_handles` ... tested": **holds as
   stated.** `T9_handles` is in `lean/SIS/HandleReclaimTheorems.lean`,
   its proof in `lean/SIS/Proof/HandleCutRun.lean` [L]; of `lean/SIS/`
   only `Tree/Bound.lean` changed since the tag [G].
7. **2.5, third paragraph**, the model of the steps ("Each step puts
   every old key its scan met, with the value the key had immediately
   before the step ... It puts no other key and deletes none"):
   **holds, the text is stale** since 6dd13845 (2026-11-27). On `main`
   the step's record writes every old key its scan met, by a copy, by
   the action's put or delete at the key, or by reclaim's row or table
   there; it puts the row; it has one operation a key (`StepTx`). It
   may put other keys and delete: the action's. The value is asked of
   the copies, in `MaintenanceOK`, a premise of the second theorem only
   (C2).
8. **2.5, fourth paragraph**, "Reclaim keeps the users' values ... with
   all of reclaim's maintenance transactions meeting this step model or
   writing only reclaim's reserved namespace":
   **holds, the text is stale** since 6dd13845. The theorem
   `Contract.PE.pe_reclaim_user_reads_steps` stands, with other
   premises: `MaintenanceOK` by operation (C2) and `CutsMeetSteps`. Read
   as written, the premise could not be met by `main`'s Java: a
   commit's record with a step is neither a step of the old model nor a
   store of reclaim's namespace alone. The reference is "of each
   record, the operations outside reclaim's namespace that are not
   copies"; that these are the user's operations as submitted, and that
   Java's marks are the copies, is tested, not proved (C-STEP's
   STEP-action, STEP-values and STEP-ops) [L], a tested link that 030-26
   does not name. The sentences on gets, scans, the rows and the limit
   hold (`JUserReadsRight`, unchanged [G]).
9. **2.5, fourth paragraph**, `iterationOK_of_stepsOK` and
   `cutOK_of_rc`: **holds as stated.** Both exist and are among the
   gate's theorems (`Axioms.lean`, lines 193 and 174) [L]. "Writes
   again" is, as before, a put or a delete at the key (`WrittenIn`) [L].
10. **2.6**, the bounds: **holds as stated** (item 5's signature; C6).
    "Distinct keys within a transaction": a record's operations, the
    action's and the plan's merged, are one a key (`Db.merge`) [J].
11. **3.1 and 3.2**, the figures and the example: **holds as stated.**
    Counted at d2cdada7: 209 `.lean` files and 67,701 lines in
    `lean/contract/`; 254 `#print axioms` lines in `Axioms.lean` (six
    removed and six added on 2026-11-27); 144 files in `statements.pin`
    [L][G]. `Contract.StepsExample.stepsOK` is an iteration of two
    steps, the second now in a commit's record whose action deletes an
    old KV met [L]. That the build and the gate pass is the gate run's
    to say, not this part's.
12. **Section 4, "One writer"**, a read that a cut overtakes: **holds
    as stated** (`Reclaim.cutIfDurable`'s comment and
    `Db.expiredIfReadBelowCut` [J]; ReclaimReaders, item 15).
13. **Section 4, "Reclaim's arithmetic and Java's steps are tested"**:
    **holds, the text is stale** in four places.
    - "it puts nothing else than those rewrites and its row and deletes
      nothing: what the model of the steps (`StepTx`) requires since
      030-35": since 8837f4b3 and 6dd13845 C-STEP checks that the record
      writes every old KV met, that each copy is of such a KV with the
      value read, that the row is put at the model's key, one operation
      a key (STEP-puts, STEP-values, STEP-ops), and every record of the
      trace against its action as submitted (STEP-action) [L].
    - "a crash at another point of reclaim's work (inside a step's
      record it is a crash before the step; after the call, a
      restart)": since 031-06 nothing is written between two records,
      so every crash point is a record's boundary or inside a record
      [I: 027-13, section 3, ONE RECORD AN ACTION].
    - "30 to 200 keys": `conformance.sh`'s reclaim set has had
      `r-maint-sd` with 20 keys since 028-51 (2026-11-24) [S].
    - The checks it names run: RC1 and RC4 at 857 CUT lines, C-STEP on
      1,345 STEP lines of 40 traces, STEP-resume on 15 traces, 0
      failing (`level3.sh`, step 8, the night of 2026-11-30) [R].
14. **Section 4, last bullet**, the stream's size checked by
    `java/stress/large.sh` in `week.sh`: **holds as stated.** `week.sh`
    runs `large.sh full` (step large-reclaim) [S]; LARGE RECLAIM OK, 10
    million keys, 152 cuts, in the week run of 2026-11-29 on d6d7ad69,
    after 031-06 and before 028-89 [R]. `LargeReclaimRun` does not call
    `maintain()` [S], so 028-89 does not touch what it checks.
15. **Section 5, item 4**, ReclaimReaders (`level3.sh`, `level4.sh`) and
    InterruptStress (`level3.sh`): **holds as stated.** `level3.sh`,
    steps 5 and 9; `level4.sh`, step 4 [S]; 36 rounds with a cut and 0
    failures in level3, InterruptStress with 22,652 `maintain()` calls
    [R]. ReclaimReaders does not call `maintain()` (finding K3-1).
16. **Section 5, item 7**, "The trace's operations are the user's
    transaction": **holds, the text is stale** since 00dfd02d. A
    record's operations are the action's and, with a step, its copies,
    its row and maybe its table. The check made for it on `main` is
    STEP-action, on the reclaim and crash sets (`level3.sh`): 23,087
    and 5,578 records against their actions as submitted, 0 failing
    [R]. The ACT lines are written from the workload's own transaction,
    not from the record (`TraceExport`, `submitted`) [S].
17. **Section 5, item 11**: **holds, the text is stale.** "since 030-34
    also the values each step writes back and no other write": C-STEP
    no longer checks "no other write" (item 13). The tests it names run
    where it says: C-CUT and C-STEP with its fault test (24 faults
    found) and STEP-resume in `level3.sh`, step 8; ReclaimStress in
    `level3.sh`, step 2, and `level4.sh`, step 3 [S][R]. They reach the
    new paths in part (section 3.3).
18. **Section 5, item 13**, ReclaimReaders on a cold cache and the
    probes after restarts from the cut stream (`level3.sh`): **holds as
    stated** (C-R, 0 failing probes in the reclaim set) [S][R].
19. **Section 6**, "A change to the writer or to reclaim ... is made in
    the model too ... and in the step check", and "This page states the
    claim as of 2026-11-23": **holds, the text is stale.** The rule was
    kept for the model, the proof, the step check and its fault test
    (C2). It was not kept for this page: 030's rule "030-26 stays true"
    asks for its update in the same change, and the page was last
    changed on 2026-11-24 [G]. Its opening says "at least until release
    2026.6"; 030's first aim since 2026-11-20 has no such end.

### 3.2. 030-38

030-38 is the record of release 2026.6 (done, 2026-11-24): its text is
exact for the tag and is not meant to follow `main`. The verdicts say
whether each guarantee holds of `main`.

20. **G6**: **holds, the text is stale** for `main`. The theorem and
    its other premises are as written (item 5). Its description of
    `StepsOK`, "puts again every key whose value predates the planned
    cut, with the value it had just before the step", is the tag's: on
    `main` the record writes the key (a copy or the action's operation),
    and the value is not in `StepsOK` (item 7). `SIS.runHandlesCut`,
    `SIS.T9_handles` and `SIS.t9_handles` exist as named [L].
21. **G7**: **holds, the text is stale** for `main`. "every maintenance
    transaction is a step of the model or writes only reclaim's
    namespace (`MaintenanceOK`); each step puts nothing else than its
    rewrites and its row ... and deletes nothing (`StepTx`, in
    `StepsOK`)": neither is what `main`'s definitions say (item 8).
    `Contract.reclaimRow` is unchanged, and `Reclaim.CURRENT_KEY_NAME`
    is `-current.txt` under `/#i/dreclaim/` [L][J]. The Core refuses a
    caller's write under `/#i/dreclaim/` (`Trans.coreKey`,
    `Db.checkLimits`) [J].
22. **G12**, as far as a cut's deletes go: **holds as stated** (C7;
    PowerLossTest, `level3.sh`, step 7: POWERLOSS OK, 8 seeds) [R]. The
    rest of G12 is another part's.
23. **G14**, the readers beside reclaim's cuts: **holds as stated**
    (item 15).
24. **Link 11**: **holds, the text is stale** for `main` ("and no other
    write": item 13).
25. **Link 13**: **holds as stated** (item 18).
26. **Section 4, item 9**, the stream's size tested by `large.sh` in
    `week.sh`: **holds as stated** (item 14).

### 3.3. Do the named tests reach the new paths?

From the scripts [S] and the night's logs of 2026-11-30 [R]:

- **A step in a commit's record, beside an action.** Reached by the
  reclaim set's six configurations without `maint` (532 steps in 30
  traces of `level3.sh`, all in commits' records) and the crash set's
  four (195 in 12). C-STEP checked 14,301 old KVs met as written by
  their record and 14,051 copies: 250 old KVs met were written by
  another operation of the record than a copy, the action's or
  reclaim's row or table; the reports do not tell these apart. The copy
  left out at a key that the action writes is tested on purpose by the
  unit test `testCopyAtAKeyTheActionWrites` (`before-commit.sh`) [J],
  and C-STEP's fault test fails if its good trace has no step in the
  record of a commit with an action (`step-faults.sh`) [S].
- **A step in a part's record.** Reached by `r-maint` and `r-maint-sd`
  (813 steps in 10 traces, none in a commit's record, with 2,154 parts
  without a step) and `c-maint` (200 in 3, across restarts and
  crashes); with eviction by `e-r-maint` (`level4.sh`, step 5), without
  STEP lines. `TraceExport` calls `maintain(100)`, the least budget,
  after every K-th user transaction.
- **The cuts of `maintain()`'s iterations.** Checked on those traces:
  569 cuts in the 10 traces, C-CUT with RC1 to RC4, and the probes
  after restarts from the cut stream.
- **A pass that M1 begins, with 028-89's rule**: **cannot tell** from
  the reports. The night ran on 028-89's code, so the iterations of the
  `maint` traces began under its rule; but the exporter counts steps in
  commits and parts, not the iterations begun by M1 against those begun
  by a commit's B, and the night keeps no trace. What would tell: the
  STEP lines of a kept trace (a pass has c = t0 + 1 after the trace's
  first iteration), or a count in the exporter's summary line.
- **A pass begun by M1's second condition** (the take no longer
  shrinks D): reached only by the unit test
  `ReclaimMaintainTester.testPassWhenTheTakeNoLongerGains`
  (`before-commit.sh`), with the test hook
  `DbBuilder.testMaintainTakeBytes`. It asserts the pass, its cut and
  the same bytes over restarts, not the values read after the cut [J].
  No trace reaches it: with the constant TAKE_MORE the first condition
  decided every pass of 028-65's sweep [I: 028-89].
- **ReclaimStress, ReclaimReaders, RestartInvariance, CrashTest,
  LoadTest, PowerLossTest and LargeReclaimRun** do not call
  `maintain()` [S]: they exercise the commits' path of 031-06 (a step
  in a commit's record, the cut decided in a commit's plan), not the
  parts.
- **Not run as gates**: `conformance.sh` fails a reclaim trace without
  a CUT or a STEP line, but not a set without a step in a commit's
  record or without one in a part's [S]; both are there today by the
  configurations' choice.

Verdict 27, for the question "do the named tests exercise the new
paths": **cannot tell** for a pass begun by M1 (above); the rest is in
findings K3-1 to K3-3.

### 3.4. Count

- holds as stated: 16 (items 1, 2, 4, 5, 6, 9, 10, 11, 12, 14, 15, 18,
  22, 23, 25, 26);
- holds, the text is stale: 10 (items 3, 7, 8, 13, 16, 17, 19, 20, 21,
  24);
- not covered: 0;
- cannot tell: 1 (item 27).


## 4. Findings

### K1. No longer true of `main`, or the model no longer Java's

None found in this part.

### K2. True in substance, the text stale

**K2-1. 030-26, 2.5, describes the step model and the premises of
release 2026.6** (items 3, 7, 8; G6 and G7 of 030-38 for `main`). Since
6dd13845 (2026-11-27) a step rides in an action's record; `StepTx` asks
that the record write every old KV met, not that it put it again and
nothing else; `MaintenanceOK` marks copies by operation. Proposed edit
of 030-26, 2.5, in words:

- first paragraph: "each step rides in the record of a commit or of a
  part of `maintain()`, beside the action's operations, and writes
  again, as copies, the values written before the planned cut";
- third paragraph: "In the model, each step scans the live keys of the
  state before its record ... The step's record writes every old key
  its scan met: by a copy, or by the action's put or delete at the key
  (Java leaves out a copy at a key that the action writes), or by
  reclaim's row or table there. It puts its current row ... and has one
  operation a key. (Until 2026-11-27, 031-06, a step was a transaction
  of its own that put nothing else and deleted nothing.)";
- fourth paragraph: "with every record of one operation a key, and
  every operation that carries the copy mark a put of an old key that a
  step's scan at that record met, with the value the key had
  immediately before the record (`MaintenanceOK`) ... agree with the
  reference made, of each record, from the operations outside reclaim's
  namespace that are not copies. That these are the user's operations
  as submitted, and that Java's marks are the copies, is tested
  (section 5, item 11)."

**K2-2. A tested link is not in 030-26's list** (items 8, 16). Since
6dd13845 the second theorem's reference rests on Java's copy marks and
on the unmarked operations being the action as submitted. Proposed
edits: section 5, item 11, add "since 031-06 (2026-11-27) every record
of the reclaim traces against its action as submitted, and the copy
marks (C-STEP's STEP-action; `level3.sh`)"; item 7, say that a record
holds the action's operations and, with a step, reclaim's copies, row
and table, and name STEP-action as its check on the reclaim and crash
sets; section 3.3, the same in one clause.

**K2-3. 030-26, section 4 and section 5, item 11, and 030-38's link
11, describe C-STEP of 2026-11-23** (items 13, 17, 24). Proposed edit of
section 4's bullet: replace "and that it puts nothing else than those
rewrites and its row and deletes nothing: what the model of the steps
(`StepTx`) requires since 030-35" by what C-STEP checks since
2026-11-27 (item 13, first point); replace the clause on crashes by
"since 031-06 nothing is written between two records: a crash is
inside a record, a crash before it, or at a record's boundary"; "20 to
200 keys". In item 11: "the values each copy writes back, and since
031-06 every record against its action as submitted".

**K2-4. 030-26 was not updated with the statements** (item 19).
`StepTx`, `MaintenanceOK` and the signature of
`pe_reclaim_user_reads_steps` changed on 2026-11-27 in pinned files;
030's rules ask that 030-26 change in the same change and that a
statement change on Frans's word. 031-06's landing records the change
and its gate (landing.md, step 1) but cites no decision that names the
statements [I]. Proposed: a log entry in 030-26 with the edits of K2-1
to K2-3 and the date as of which it describes `main`; the opening's
"at least until release 2026.6" brought in line with 030's first aim;
the statement change of 2026-11-27 put before Frans for his word, with
6dd13845's diff of the three definitions. 034-02, the release
checklist, already asks that 030-26 say what the release's commit
proves and tests, so release 2026.7 cannot be tagged with the page as
it is [I].

**K2-5. 030-38 is exact for the tag only** (items 20, 21, 24).
Proposed: no edit of 030-38, a record; release 2026.7 gets its own
list, as 030-38's log says ("Later releases get their own list"), with
G6 and G7 in `main`'s words (K2-1) and STEP-action in link 11. A 028
entry to register: "the guarantees of release 2026.7 as a list (030)".

**K2-6. Two stale texts beside the claim.**
`java/stress/conformance.sh`, the comment of `r-maint-sd` ("M1 begins
iterations for the next one's cut too, before the commits' rule of
growth", 028-51): M1 has no such rule since the port (C9). The entry
028-89 does not say why `lean/` did not change (C8). Proposed: the
comment corrected with the next change of the script; one sentence in
028-89's entry, citing this part's C8.

### K3. A named check that does not reach the new code

**K3-1. The tests that 030-26 names for Java's cuts made while it runs
do not call `maintain()`** (items 15, 17; section 3.3). ReclaimStress
and ReclaimReaders reach the commits' path only. `maintain()`'s parts
and passes are reached by the `maint` traces (`level3.sh`, `level4.sh`),
InterruptStress, the unit tests and the user apps (`week.sh`), which
item 11 does not name. Proposed: item 11 names them; a 028 entry, "a
`maint` option in ReclaimStress and ReclaimReaders: `maintain(budget)`
calls between the transactions, with the same checks", small (the two
harnesses, two lines in `level3.sh` and `level4.sh`).

**K3-2. No gate that the reclaim traces reach both kinds of step
record, or a pass** (section 3.3). Proposed: a 028 entry: `TraceExport`
counts the iterations begun by M1, and `conformance.sh reclaim` fails
if its set has no step in a commit's record beside an action, none in
a part's record, or no pass; small.

**K3-3. M1's second condition is reached by one unit test with a hook,
and no check reads values after that pass's cut** (section 3.3).
Proposed: the test also reads every live key after the cut, in both
runs; or a trace configuration with `testMaintainTakeBytes` in the
reclaim set, so that C-CUT and C-STEP check such a pass. The model does
not depend on which condition began the pass (C8), so this is a test
of Java's code on that path, not of a new premise.


## 5. What was not checked

- Nothing was run. That `lean/contract/` builds and its gate passes at
  d2cdada7 is taken from 6dd13845's message and 031-06's landing [I];
  030-41's gate run decides it. That the pins match is taken from the
  night's LEVEL 2 OK (step 0) [R].
- The proofs themselves were not read, only the statements and
  definitions named above; `ReclaimValuesExample.lean` was not read.
- `lean/Check/Steps.lean`'s C-STEP was read against `StepTx` and
  `MaintenanceOK` by eye: it is a checker of its own in `lean/`, not
  the contract's definitions run, as at release 2026.6 (030-27). C-CUT
  and C-S (`lean/TraceCheck.lean`) were not read beyond their summary.
- The tree checker's C-T5 and C-T9 on a step's touch
  (`lean/Check/Tree.lean`, changed on 2026-11-27), `treeconf.sh` and
  `contractconf.sh` on the reclaim set: not read; they belong to the
  writer's part.
- Java: `Reclaim.plan`, `planCommit`, `planPart`, `planStep`,
  `finishPlan`, `planSafe`, `planCut`, `applyCut`, `cutIfDurable`,
  `passDue`, `passTaken`, `maintainTakeTarget`, `Db.executeLocked`,
  `planMaintenance`, `merge`, `putKvs` and `FileStream.pretruncate` were
  read. Not read: `Reclaim.initFromDb` (a start, in full),
  `Db.chargeStep`, `Db.touchPaths`, `Db.store` and `TransSeq.takeTo`
  beyond 028-89's diff, `Db.maintain`'s loop and `giveWayToWriters`,
  `GetMany`'s `endKey` and `valuesBefore`, `FileStream`'s open with a
  gap and its batch of deletes, `TraceExport` beyond its ACT lines and
  its `maintain` call.
- The trace format's `OP C` and `ACT` lines (027-02) and the stream
  format's copy mark (027-03): not read.
- Whether the user apps of `week.sh` check reads after `maintain()`'s
  cuts: taken from `apps.sh`'s header, not from the apps.
- `count-gates.sh` (G5, `maintain()` back to empty) passed in the night
  [R]; its limits and its label "calls returning true", from before
  `maintain(int budget)` returned nothing, were not checked.
- The cost statements, threads and the Pub layer are outside this part,
  as they are outside the claim.
