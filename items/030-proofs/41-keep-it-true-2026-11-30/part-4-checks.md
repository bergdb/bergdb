# 030-41, part 4. The checks, the pins and the claim's frame

Audited on 2026-11-30 against `main` at d2cdada7, for 030-41 ("keep it
true"; Frans, 2026-11-30).

**What.** The machinery that keeps 030-26's claim true: the checks of
the tested assumptions (030-26, section 5; 030-38, sections 2.5 and 3),
the pins and the trusted closure (030-26, sections 3.2 and 6; 030-15),
`lean/` since release 2026.6, and the claim's frame (030-26, sections
1, 3.2, 3.3, 4 and 6). The content of the claim, area by area, is in
the other parts of 030-41.

**Against what.** `main` at d2cdada7 (2026-11-30, 19:46), compared with
the tag `release-2026.6` (the tag object 32973c8a, on the commit
bbcd802f of 2026-11-23, 23:12). Between them: 386 commits, 73 of them
with a change under `java/src/bergdb/core`, `dag` or `stream`, and 18
files of `lean/` changed (878 lines added, 371 removed). 030-26 was last
changed on 2026-11-24 (33193b20, 028-50); 030-38 is done since
2026-11-24, the record of release 2026.6.

**How.** By reading and by Git. Nothing was built and no test was run,
but `lean/contract/pins.sh` (a second, no build): PINS OK, 144 files,
at d2cdada7. No file of `java/` or `lean/`, no script, and neither
030-26 nor 030-38 was changed. The reports read are the newest of each
kind: the night run 2026-11-30-1140 (NIGHT OK, 188 minutes, on
f736274b) with its step outputs, and the week run 2026-11-29-1913
(WEEK OK, 343 minutes, on d6d7ad69). The gate's output is of a
separate run on d2cdada7 (section 5).

**The sources**, named at each entry: *script* (read in the script at
d2cdada7), *report* (read in a run's report or a step's output),
*Lean* (read in the Lean file), *Java* (read in the Java file), *Git*
(`git log`, `git diff`), *item* (taken from an item, not checked
further).

**The verdicts:** "as stated"; "true, the text is stale" (the
substance holds, the words do not describe `main`); "not so today".

The words proved, reduced and tested are 006-26's.


# 1. The tested assumptions' checks

The scripts today (script): `night.sh` runs `before-commit.sh`,
`core-build.sh`, `transcheck.sh`, `level1.sh` to `level4.sh` in full,
`count-gates.sh`, `lean-tests.sh`, `tree-tests.sh`, the night tests,
`harness-soak.sh -r 2`, `fuzz.sh 12`, `unlinkfuzz.sh`,
`kill-restart.sh 1000`, `conformance.sh medium`,
`contractconf.sh medium`, pecmp on the medium set,
`apptraces.sh night`, and the two steps on the day's seeds
(conformance-day, contract-day). `week.sh` runs `before-commit.sh`,
then `large.sh full` and `conformance.sh large` in clones of their own
beside `apps.sh` quick, soak and kill, `kill-restart.sh` with 1,000
kills on each of three seeds, `fuzz.sh 60`, `unlinkfuzz.sh`,
`harness-soak.sh` (ten rounds), `apptraces.sh week` and `android.sh`.

Since the tag (Git): `level1.sh`, `level2.sh`, `level4.sh`, `night.sh`,
`before-commit.sh`, `kill-restart.sh`, `apptraces.sh`, `treeconf.sh`,
`contractconf.sh`, `transcheck.sh` and `lean/contract/check.sh`,
`pins.sh` and `gate.sh` are unchanged. `level3.sh` changed in its
header's comments only (852eb6fc, 8f3a5510). `week.sh` runs the same
steps with the same seeds and sizes, two of them beside the others
since 028-64 (986ccfa9, ae21e811). `conformance.sh` got the
configuration r-maint-sd in its reclaim set (028-51, 68386bc6) and
C-STEP's new counts (031-06, 2ac6bfbc).

The last runs (report). In the night run 2026-11-30-1140, on f736274b,
all 21 steps are ok. The eleven night runs since 2026-11-23 each have
level2 ok; two of them failed in another step and were followed by a
passing run the same day (2026-11-27-1843, apptraces; 2026-11-28-1144,
count-gates). In the week run 2026-11-29-1913, on d6d7ad69, all 14
steps are ok; of the five week runs since the tag, two failed
(2026-11-25-1409, apps-soak-cc and large-reclaim; 2026-11-28-0330,
apps-kill-cc) and the last two passed.

## 1.1 The items of 030-26, section 5

1. **Java's writer is PE.** As stated.
   - The tree checker on the small, drain and reclaim sets:
     `level2.sh`, step 8 (script). Report: 7,240, 14,120 and 7,545
     transactions, TREECONF OK. On the day's seeds: night.sh's
     contract-day, `TREE=1 contractconf.sh` (script); report: 195
     traces, seeds 20787000 to 20787009.
   - The contract checker: `level2.sh`, step 8b, small and drain
     (report: 70 and 110 traces, every failure count 0); the medium
     set, night.sh's contract-medium (27 traces, 13,017 transactions);
     the day's seeds, contract-day; the apps' workloads, night.sh's
     apptraces (11 traces of 9 apps) and week.sh's apptraces-week (19
     traces of 14 apps).
   - `TransCheck`: on in the unit tests of `before-commit.sh`
     (`-Dtranscheck=1`, script); the f-tests with it in
     `stress/transcheck.sh`, a step of `night.sh` (report: 2,945,627
     transactions, no failure); in `week.sh` the steps apps-soak-cc,
     apps-kill-cc, kill-restart-cc (the third seed) and
     harness-soak-cc (rounds 7 to 9), and apps-quick-cc in
     `week.sh short` (script; report: 8,472,797, 57,976, 64,433 and
     122,031 commits checked, no failure).
   - pecmp: `level2.sh`, step 8c (report: 70, 110 and 15 traces, 0
     differ), and contract-day.
   - The copy pinned and its hash checked: `level2.sh`, step 0.
   - The text says less than runs: the contract checker and the bridge
     checker also run on the reclaim set on the day's seeds, and pecmp
     also on the medium set (night.sh's pecmp-medium).
2. **A synced append is durable.** As stated. CrashTest: `level2.sh`,
   step 5, `level3.sh`, step 4, `level4.sh`, step 3. PowerLossTest:
   `level3.sh`, step 7 (report: 8 seeds, 488 cold recoveries; with
   forcing off 496, and 96 hole images counted, none recovered).
   `kill-restart.sh`: night.sh's kill-restart (report: 1,000 kills,
   seed 20261130); week.sh's kill-restart-week and kill-restart-cc
   (1,000 kills on each of the seeds 207861 to 207863).
3. **A crash leaves at most a torn tail.** As stated (item 2's tests).
4. **One writer.** As stated. ReclaimReaders: `level3.sh`, step 5
   (report: three runs of 12 rounds, each round with a cut, 0
   failures), `level4.sh`, step 4. The eviction readers' tests:
   `level4.sh`, steps 1 and 4. InterruptStress: `level3.sh`, step 9;
   since 028-90 (8f3a5510, 2026-11-29) it also calls
   `maintain(budget)`. jcstress: by hand, before a release; its last
   recorded run is that of release 2026.6 (item: 026-27), and
   `night.sh`, `week.sh` and `timing.sh` do not run it (script).
5. **The bytes decode to what was written.** As stated. RestartStress:
   `level1.sh`, step 4, `level2.sh`, steps 2 and 3. RestartInvariance:
   `level1.sh`, step 5, `level2.sh`, step 4, `level3.sh`, step 3,
   `level4.sh`, step 3. `kill-restart.sh`: item 2.
6. **Java's readers are the model's.** As stated. The GET and SCAN
   lines of every traced transaction: `level2.sh`, steps 8 and 8b
   (report: 28,960 GET and 7,240 SCAN lines on the small set, 56,480
   and 14,120 on drain, no failure); night.sh's contract-medium
   (52,068 and 13,017) and contract-day. The LIVE lines: `level2.sh`,
   step 8b (report: 1,807,083 and 885,958 LIVE lines).
7. **The trace's operations are the user's transaction.** As stated.
   `conformance.sh` in `level2.sh`, step 7, `level3.sh`, step 8,
   `level4.sh`, step 5. A check added since the tag, not in the text:
   since 031-06 every record of the reclaim and crash sets is compared
   with its action as submitted (C-STEP's STEP-action, on the trace's
   ACT lines; `level3.sh`, step 8; report: 23,087 and 5,578 records).
8. **A refused transaction changes nothing.** As stated. The three
   tests are annotated tests of the unit group (Java), which
   `before-commit.sh` runs. DbTesterLimits got the tests of L9 on
   2026-11-28 (0c9d95c3).
9. **What the traced run shows holds in every run.** As stated.
   RestartInvariance: item 5. EvictionInvariance: `level4.sh`, step 2,
   only. `conformance.sh`'s runs B and E: `level2.sh` to `level4.sh`
   (run E is the evict set's: `level4.sh`, step 5, and
   conformance-day).
10. **Java's records and dirty nodes are the model's.** As stated.
    The trace checker: `level2.sh`, step 7 (report: 70 and 50 traces),
    `level3.sh`, step 8 (40 and 15), `level4.sh`, step 5 (54); the
    medium set and the day's seeds in `night.sh` (9 and 215 traces);
    the large set in `week.sh` (report: 12 traces, CONFORMANCE OK);
    the apps' workloads in both.
11. **RC1 and RC4 at each cut; Java's steps are the model's.** True,
    the text is stale. The checks run where the text says: `level3.sh`,
    step 8 (report: C-STEP's fault test, 24 faults found; reclaim set,
    40 traces, C-CUT 0 of 857 CUT lines fail, C-STEP 0 of 23,127
    transactions fail, 1,345 STEP lines, 1,032 iterations; crash set,
    15 traces, C-STEP 0 of 5,593, STEP-resume 916 restarts, 131 of
    them crashes); ReclaimStress in `level3.sh`, step 2, and
    `level4.sh`, step 3. What C-STEP checks changed with 031-06
    (Lean: `lean/Check/Steps.lean`; 8837f4b3, 97954827, 2026-11-27):
    a step rides in the record of a commit or of a part of
    `maintain()`, so "no other write" no longer holds and is no longer
    checked. Today: the record writes every old KV met (a copy, or the
    action's put or delete at its key), each copy writes the value
    read, the record has one operation a key and puts the row at the
    model's key, each copy is of an old KV met, and the operations
    that are not copies are the action's as submitted (STEP-action).
    The model of the steps was restated the same day (section 2).
12. **A trace's lines are Java's change.** As stated. The trace
    checker in `level2.sh` to `level4.sh`; the tree checker and the
    contract checker's completeness check in `level2.sh` (steps 8 and
    8b).
13. **Java's startup builds what the stream holds.** As stated.
    `conformance.sh` in `level2.sh` to `level4.sh`; ReclaimReaders on a
    cold cache in `level3.sh`, step 5, and `level4.sh`, step 4; the
    probes after restarts from the cut stream in `level3.sh`, step 8.
14. **Java's count bounds the joins of inner nodes at height two and
    above.** As stated. C-T8 is one of the tree checker's checks
    (Lean: `lean/Check/Tree.lean`; script: `treeconf.sh` sums "C-T8
    bound"), on the tree sets of `level2.sh`, step 8, and of
    contract-day. `DagTester.testDirtyNodeBoundOfPe` runs at node
    sizes 8, 14, 30 and 62 and reads `Dag.statJoinsByHeight` (Java).
    The three tests of `DbTesterDirtyCount` exist and are annotated
    (Java). Added since the tag, not in the text:
    `DagTester.testDirtyNodeBoundOfTheWorstPath` (028-72, 860206f7).

## 1.2 030-38, sections 2.5 and 3

- **G11 to G14** (section 2.5). As stated: the tests and scripts are
  those of items 8, 2 and 3, 5, and 4 above.
- **The links** (section 3). As stated for links 1, 6, 7, 9, 10, 12
  and 13. Link 11's "and no other write", G7's assumption on `StepTx`
  and `MaintenanceOK`, and G8's "without failing on it" describe
  release 2026.6, not `main` (031-06; 028-44). 030-38 is the record of
  that release and is not edited.

## 1.3 The runs and the code after them

- **After the night run's commit** (Git, f736274b to d2cdada7): 45
  files of `java/` changed, in comments, Javadoc and the Pub API's
  guide (`package.html`), but for two: `Reclaim.java`, where 028-93
  (54604267) changed the unit test `testWarmupBeforeTheLock` and
  added one, tests only; and `E5Threads.java` (0a804649, 7 lines),
  an app of `apps.sh`. No file of `lean/` changed. So no step of the
  night run is on code older than `main`'s Core; the changed unit
  tests ran in the `before-commit.sh` of their landing (item: 028-93,
  BEFORE COMMIT OK, 1,787 unit tests). E5Threads as changed for
  031-08's UA-3 has not run in a week run.
- **After the week run's commit** (Git, d6d7ad69 to f736274b): 028-89
  (7817c198, ff76bc5b, 2026-11-30) changed the Core: `Db.java`,
  `DbBuilder.java`, `DbStarter.java`, `Reclaim.java` and
  `TransSeq.java`, about 40 lines of code, and
  `ReclaimMaintainTester.java`: `maintain()`'s pass begins once the
  take before it has reached the stream's last record. The checks
  that only `week.sh` runs have not run on it: the large conformance
  set (item 10), the apps' workloads at the week's sizes (items 1 and
  10), `TransCheck` in the apps' soak and kill rounds, in a seed of
  the kills and in the harness soak (item 1), the 3,000 kills (items
  2, 3 and 5), and `large.sh`'s bound on the kept bytes (030-26,
  section 4). The night run of 2026-11-30 has 028-89.
- **jcstress** (item 4): last run for release 2026.6; every change of
  the Core since the tag is after it.


# 2. The pins and the trusted closure

- **The pin file's changes** (Git). Two commits since the tag changed
  `lean/contract/statements.pin`: 55daafa3 (2026-11-24, 028-44), the
  line of `ContractCheck.lean`; 6dd13845 (2026-11-27, 031-06), the
  lines of `Axioms.lean`, `Contract/Complete.lean`,
  `Contract/ReclaimSteps.lean`, `Contract/ReclaimValues.lean` and
  `Contract/Trace.lean`. Six pinned files changed; the file has 144
  lines, as at the tag.
- **`ContractCheck.lean`** (55daafa3). As stated. The contract checker
  fails a trace with a shape fault. It is pinned as a checker's main
  file; no statement changed. The decision: Frans registered 028-44 on
  2026-11-24 (006-33, point 3; 030's log). The gate: GATE OK, recorded
  in 028-44. 030-26, 2.1, was updated in the same commit.
- **`Contract/ReclaimSteps.lean`: `StepTx` restated** (8837f4b3,
  6dd13845). True, the text is stale.
  - The definition (Lean). Its first conjunct was "every old KV met is
    a key that the step puts" (`∈ putKeys ops`) and is "every old KV
    met is a key of an operation of the record" (`∈ ops.map Op.key`: a
    copy, or the action's put or delete). Its fourth conjunct,
    `StepOpOK` of every operation (each a put of an old KV met with
    the value before, or the row; no delete), is removed, and with it
    the argument `j`. `StepOpOK` moved to `ReclaimValues.lean`, without
    the row's case.
  - The statements that change through it: `iterationOK_of_stepsOK`,
    `reclaim_java_reads_steps` and
    `Contract.PE.pe_reclaim_reads_steps` (G6), whose premise `StepsOK`
    asks less of a step's record; their proofs are unchanged but
    `step_covers` (item: 031-06, landing notes).
  - The decision: 031-06, section 8: Frans chose A1 (e), one record an
    action, on 2026-11-27 (14:30). Section 6, Q1, names as a cost of
    that option "the contract model of a step to restate"; section 9,
    step 1, names `StepTx` with its gate. The restated definitions are
    described in 031-06's landing notes. 030 has no line of it: not
    its readme's map or log, and no subitem.
- **`Contract/ReclaimValues.lean`: `MaintenanceOK` and the reference
  restated** (8837f4b3, 6dd13845). True, the text is stale.
  - The definitions (Lean). `maintenance` marked a transaction
    (`Nat → Bool`) and marks an operation (`Nat → Op → Bool`, the copy
    mark). `MaintenanceOK` said: a marked transaction writes only
    reclaim's namespace or meets `StepTx`. It says: every record has
    one operation a key, and every marked operation is a copy
    (`StepOpOK`) of a step's scan at that record. `userTransactions`,
    the reference, took the operations at user keys of the unmarked
    transactions and takes, of every record, the operations at user
    keys that are not marked.
  - The statement: `Contract.PE.pe_reclaim_user_reads_steps` (G7) and
    `reclaim_user_reads_steps` take `CutsMeetSteps` where they took
    `CutsMeetMaintenanceSteps`, which is removed.
  - Tested, not proved, since this change (Lean: the file's header):
    that the operations without the mark are the action as submitted
    (C-STEP's STEP-action).
  - The decision: as for `StepTx`.
- **`Axioms.lean`** (8837f4b3). As stated for the count: 254 lines
  `#print axioms` at the tag and today (Lean). Six names removed:
  `StepTx.put_value`, `StepTx.no_delete`, `StepTx.preserves_users`,
  `CutsMeetMaintenanceSteps.cutsMeetSteps`,
  `ValuesExample.extra_put_rejected` and `extra_delete_rejected`. Six
  added: `applyOps_drop_copies`, `record_preserves_users`,
  `ValuesExample.unmet_copy_rejected`, `delete_copy_rejected`,
  `unwritten_rejected` and `mixed_step`. 030-26 and 030-38 cite none
  of the twelve.
- **`Contract/Complete.lean` and `Contract/Trace.lean`** (8837f4b3).
  As stated. The contract checker's grammar and parser take the line
  `OP C`, a copy, as a put (027-02). No statement changed.
- **The pin in the same commit** (030-26, 3.2: "a change to one must
  change that file in the same commit"). Not so today for 8837f4b3: it
  changed five pinned files and not `statements.pin`; 6dd13845, eight
  minutes later, changed the pin. Both are on the branch merged into
  `main` at 5b88cc80 (2026-11-27, 17:01), so no commit of `main`'s
  first-parent line has a pin that fails. `gate.sh` with a base before
  8837f4b3 reports it in its step 5 ("commits that changed pinned
  files without ...") and prints GATE FAILED: its loop was replayed
  with Git from the base `release-2026.6`, and names 8837f4b3 with
  the five files and no other commit. The gate without a base does
  not look at commits (section 5).
- **The theorems cited exist** (Lean). As stated. 030-26 and 030-38
  cite 37 theorems of the gate by name; each is a theorem of
  `lean/contract/` and a line of `Axioms.lean`. The three cited
  outside the gate are where the texts say:
  `Contract.PE.pe_rootFilled_hist` (`Contract/Proof/
  DnbFillHistory.lean`, not in `Axioms.lean`, as 030-38, G8, says),
  `SIS.T9_handles` and `SIS.t9_handles` (`lean/SIS/`). The
  definitions cited (`StepTx`, `MaintenanceOK`, `FillOk`, `HoldsView`
  and the others) exist, and so do the files and the Java tests
  named.
- **The gate's theorems not cited.** True, the text is stale. Of the
  254, 217 are not named in either text: 50 examples, 7 soundness
  theorems of the checkers, and 160 others (the general forms that the
  PE theorems apply, the bridge's, the reclaim scheme's and the
  dirty-node bound's steps). Neither text says what the gate's other
  theorems are; 030-26, 3.1 and 3.2, speak of "254 theorems" as if of
  one kind. Of the six added on 2026-11-27, `applyOps_drop_copies` and
  `record_preserves_users` carry 2.5's argument today and are not
  named.
- **The pins every night** (030-26, sections 3.2 and 6). As stated.
  `level2.sh`, step 0, runs `lean/contract/pins.sh` (script), and
  `night.sh` runs `level2.sh` in full. Report, night run
  2026-11-30-1140: "144 files have their pinned hashes". level2 is ok
  in each of the eleven night runs since 2026-11-23.
- **`Statements.lean`, `gate.sh`, `pins.sh`, `pin.sh`.** As stated:
  unchanged since the tag (Git).


# 3. `lean/` since the tag

18 files (Git: `git diff --stat release-2026.6..d2cdada7 -- lean/`).
Trusted means in the pinned closure of the statements.

- `lean/contract/Contract/ReclaimSteps.lean` (77 lines). Trusted, and
  proof. 031-06. Stale words: 030-26, 2.5, section 4 and item 11
  (section 4 below); 030-38, G6 and G7, as a record.
- `lean/contract/Contract/ReclaimValues.lean` (251). Trusted, and
  proof. 031-06. Stale words: the same.
- `lean/contract/Axioms.lean` (12). Trusted, the gate's list. 031-06.
  The count the texts give, 254, holds.
- `lean/contract/Contract/Complete.lean` (4) and `Contract/Trace.lean`
  (6). Checker (the contract checker's grammar and parser), pinned.
  031-06. Not mentioned in the texts.
- `lean/contract/ContractCheck.lean` (22). Checker, pinned. 028-44.
  030-26, 2.1, says it; 030-38, G8, says the earlier state, as a
  record.
- `lean/contract/statements.pin` (12). Data, the pins.
- `lean/contract/Contract/ReclaimStepsExample.lean` (18) and
  `ReclaimValuesExample.lean` (89). Proof, the examples that show the
  statements are not vacuous. 031-06. 030-26, 3.2, cites
  `Contract.StepsExample.stepsOK`, which exists; its iteration still
  has two steps, the second now in a commit's record (item: 031-06,
  landing notes).
- `lean/contract/faults.sh` (22). Test of the contract checker (the
  fault fillmb). 028-44.
- `lean/Check/Steps.lean` (206). Checker, the trace checker with
  C-STEP. 031-06 (8837f4b3; 97954827, the review's fixes). Stale
  words: 030-26, section 4 and item 11.
- `lean/Check/Tree.lean` (60), `lean/Check/TreeRun.lean` (6) and
  `lean/TreeCheck.lean` (4). Checker, the tree checker: `OP C` is a
  put and a copy, C-T5 and C-T9 take the copies and the row as the
  step's touch keys. 031-06. C-T6 and C-T8, which the texts name, are
  unchanged.
- `lean/TraceCheck.lean` (30). Checker, the trace checker's program:
  the ACT lines, STEP-action's counts. 031-06.
- `lean/SIS/Tree/Bound.lean` (328). The tree model's file of Java's
  count and of the limits; not pinned, not in the contract package.
  Two changes: `Limits.release.maxSegs` is 147, L9's 1,024 bytes
  (0c9d95c3; Frans, 2026-11-28, 031-06, O1); `Params.nodesALevel`
  restated from Java's count on the worst path, with new theorems
  proved by `decide` (2ca7b632, 028-72). `dirtyNodeBound`, which C-T8
  runs, is unchanged. 030-26 and 030-38 name none of the changed
  things; the theorems of 028-72 are outside the gate and outside the
  claim.
- `lean/test-traces/step-faults.sh` (80). Test of C-STEP (its fault
  test; 24 faults found today, 23 on 2026-11-27).
- `lean/README.md` (22). Text.

No file of `lean/pecmp/` or `lean/contractcheck/` changed, and not
`lean/SIS/Tree/Pe.lean`, the tree checker's copy of PE, nor
`Contract/PeWriter.lean` (Git).


# 4. The claim's frame

## 4.1 The header and section 1

- "Kept up to date with `main`, at least until release 2026.6". True,
  the text is stale: the release was made on 2026-11-24; 030's aim 1
  since 2026-11-20 has no end date.
- "describes `main` as of 2026-11-23". True, the text is stale: the
  log has three entries of 2026-11-24, and `main` has moved (2.5 and
  section 4 below).
- "The claim is for the code on `main` since 2026-11-19 (record
  format 8)." True, the text is stale: `main` writes record format 9
  since 2026-11-27 (Java: `StoredTrans.RECORD_FORMAT`; 26409223;
  Frans, 2026-11-27, 031-06, A3) and refuses a database of format 8.
- "Release 2026.6, of 2026-11-24, has the theme 'proven algorithms'".
  As stated (item: 026). The tag's commit is of 2026-11-23, 23:12.
- "histories of fewer than 2^48 − 1 transactions with distinct keys in
  each". As stated (Lean: the premises `hlen` and `hk` of
  `pe_reclaim_user_reads_steps`).
- "030-38 lists these guarantees for release 2026.6 as a closed list,
  G1 to G14". As stated. No list exists for `main` or for 2026.7.

## 4.2 Sections 3.1 to 3.3

- "209 files, about 68,000 lines; the gate checks 254 theorems". As
  stated: 209 `.lean` files and 67,701 lines in `lean/contract/`
  (Git), 254 theorems (Lean; the gate's line 3).
- "The 254 theorems of `lean/contract/Axioms.lean` rest only on Lean's
  three standard axioms". As stated (section 5).
- "`lean/contract/statements.pin` (144 files)". As stated.
- "A change to one must change that file in the same commit". Not so
  for 8837f4b3 (section 2).
- "`lean/contract/pins.sh` checks the hashes every night (`level2.sh`,
  step 0)". As stated.
- The three examples named exist and are lines of `Axioms.lean`. As
  stated.
- "`lean/contract/gate.sh` checks the first three." As stated
  (script).
- Section 3.3: items 1, 6, 10 and 13 are the links; the traces are
  027-02's; `contractVerdict_sound` is a theorem of the gate. As
  stated. 027-02 has the copy mark and the ACT lines since 031-06.

## 4.3 Section 4

- "node sizes 8 to 62, short and long keys, deletes, drains, restarts,
  crashes, eviction, reclaim". As stated (script: the sets of
  `conformance.sh` and `treeconf.sh`).
- "the first 60 to 800 of each database". True, the text is stale:
  `apptraces.sh` takes the first 60 to 400 user transactions in its
  night mode and 10 to 800 in its week mode (script; unchanged since
  the tag). Report: the traces of the week run have 5 to 800.
- `TransCheck`'s limits. As stated as far as checked:
  `TransCheck.java` is unchanged since the tag (Git).
- The platform: `FileStream(dir)` and `FileStream(dir, false)` exist
  (Java). As stated.
- "Every step of every iteration in those traces is checked against
  the model of the steps". As stated.
- "C-STEP also checks that each step writes back, at every old key
  its scan met, the value the scan read ..., and that it puts nothing
  else than those rewrites and its row and deletes nothing: what the
  model of the steps (`StepTx`) requires since 030-35". True, the text
  is stale since 031-06 (section 1.1, item 11; section 2).
- "a crash at another point of reclaim's work (inside a step's record
  it is a crash before the step; after the call, a restart)". True,
  the text is stale: a step has no record or call of its own since
  031-06; it rides in a commit's or a part's record.
- "configurations the traces do not reach (30 to 200 keys, node sizes
  8 and 14 ...)". True, the text is stale: the reclaim set has 20 to
  200 keys since 028-51's r-maint-sd (script); node sizes 8 and 14
  hold.
- "`java/stress/large.sh` checks a bound on the kept bytes, in
  `week.sh`". As stated (report: LARGE RECLAIM OK, seed 20786, 10
  million keys, 152 cuts).
- "the count gates in `night.sh`, `timing.sh`". As stated for
  `night.sh` (report: COUNT GATES OK). `timing.sh`'s runs were not
  read.

## 4.4 Section 2.5, as far as section 2's changes reach

True, the text is stale, in these sentences (Lean: section 2):

- "each step a small transaction that writes again the values written
  before the planned cut": a step is no transaction of its own.
- "Each step puts every old key its scan met ... It puts no other key
  and deletes none": the record writes every old KV met, by a copy or
  by the action's put or delete at its key, and holds the action's
  operations too.
- "with all of reclaim's maintenance transactions meeting this step
  model or writing only reclaim's reserved namespace": the premise is
  on the copies, marked by operation, in records with one operation a
  key.
- "Reclaim's transactions add no operations to that reference": the
  copies and the operations in reclaim's namespace add none; the
  action's operations of the same record do.

Whether the sentences of 2.5 are otherwise right is the part of
030-41 on reclaim.

## 4.5 Section 6 and the last line

- "Every change to the proofs passes `lean/contract/gate.sh` before it
  lands on `main`". As stated for the two changes of the contract
  package since the tag: 028-44 and 031-06 each record GATE OK (254
  theorems) (item). The two changes of `lean/SIS/Tree/Bound.lean` are
  outside the package; 028-72's commit records `lake build`.
- "A statement changes only by Frans's decision, and the change shows
  in `statements.pin`." As stated, with section 2's two notes: the
  decision is 031-06's on the design, and the pin came one commit
  after the change.
- "`level2.sh`, in `night.sh`, checks the hashes ... (step 0) ... and
  it compares the tree checker's copy of PE with the proved writer
  (pecmp, step 8c)". As stated.
- "The tests of section 5 run as the code changes ... on new seeds
  each day". As stated (report: seeds 20787000 to 20787009; a night
  run on each day from 2026-11-23 to 2026-11-30).
- "A change to the writer or to reclaim ... is made in the model too
  ... or in the model of reclaim's steps with its proof and in the
  step check." As stated: 031-06 changed the model of the steps, its
  proof, C-STEP and its fault test in one landing.
- "This page states the claim as of 2026-11-23, with the theorems and
  items of that day." True, the text is stale (4.1).

## 4.6 The rule "030-26 stays true"

030-26 changed in five commits since the tag (Git): bdd50946 (the
review of 2026.6), 55daafa3 (028-44), 5f8395e7 (028-46), ace0a1bb
(028-45) and 33193b20 (028-50), all of 2026-11-24, each in the commit
of its change. As stated for those.

Commits since then that changed a proof, a tested assumption or a
check that covers one, without a change of 030-26:

- 8837f4b3, 6dd13845, 97954827 (2026-11-27, 031-06): the statements
  `StepTx` and `MaintenanceOK`, their proofs, C-STEP with STEP-action,
  the trace format. Stale since: 2.5, section 4, item 11.
- 2ac6bfbc, 852eb6fc (2026-11-27, 031-06): `conformance.sh`'s sums of
  C-STEP's new counts; `level3.sh`'s header.
- 26409223 (2026-11-27, 031-06): record format 9. Stale since:
  section 1.
- cdd3a541 (2026-11-27, 031-06): the admission check refuses an
  action whose index nodes pass 7/8 of the record's limit
  (`StoredTrans.actionDirtyLimit`; Java: `Db.java`), where 030-26,
  2.7, says "past the record limit". For the part of 030-41 on the
  bounds.
- 68386bc6 (2026-11-24, 028-51): a configuration added to the reclaim
  set. Stale since: section 4's "30 to 200 keys".
- 860206f7, 2ca7b632 (2026-11-28, 028-72): a unit test of Java's
  count on the worst path and its theorems in the tree model. Nothing
  in 030-26 is stale by them; item 14 does not name the test.
- 0c9d95c3 (2026-11-28, 031-06, O1): L9 and its tests in
  DbTesterLimits (item 8's class). Nothing stale.
- 8f3a5510 (2026-11-29, 028-90): InterruptStress calls
  `maintain(budget)` (item 4's harness). Nothing stale.

The rule's own words, "at least until release 2026.6", ended with
that release; 030's aim 1 keeps it. No decision is recorded on
whether the rule holds after 2026.6.


# 5. The gate

A run of `lean/contract/gate.sh` with no base, on `main` at d2cdada7,
made apart from this audit on 2026-11-30 (its output ended at 20:00).
Its 260 lines were read: 254 lines of axioms, each naming only
`propext`, `Classical.choice` and `Quot.sound` or a part of them, and
these:

    1. lake build passes
    2. no sorry, admit, native_decide or axiom
    3. the standard axioms only (254 theorems)
    5. the statements pinned: 123 files of the main theorems'
       closure, 144 pinned
    GATE OK
    exit 0

Step 4, and step 5's check of each commit, need a base and did not
run. The counts are 030-26's: 254 theorems, 144 files pinned. The
lines of `pe_meetsTop_start`, `pe_full`, `pe_accepts_java`,
`pe_reclaim_reads_steps`, `pe_reclaim_user_reads_steps`,
`contractVerdict_sound`, `pe_dirtyNodeBound_twoJoinLevels_history` and
of the six theorems added on 2026-11-27 are in the output.


# Findings

## K1

None. Every check that the claim rests on runs, in the script and
step that 030-26 names; no pinned statement changed without a recorded
decision of Frans's; the gate passes on d2cdada7.

## K2. Stale text, the substance holds

- **K2-1. 030-26 describes reclaim's steps as they were until
  2026-11-27.** The pinned statements `StepTx` and `MaintenanceOK`
  and the check C-STEP changed with 031-06 (sections 1.1, item 11; 2;
  4.3; 4.4). The theorems are proved and gated, the checks run and
  pass. Proposed: edit 030-26, 2.5 (the step in a commit's or a
  part's record; what the record writes; the copy mark; the reference
  made of every record's operations at user keys that are not
  copies; `applyOps_drop_copies` and `record_preserves_users` named;
  tested, not proved: that the unmarked operations are the action as
  submitted), section 4, "Reclaim's arithmetic and Java's steps"
  (C-STEP's checks as `lean/Check/Steps.lean` lists them; the crash
  points), and section 5, item 11 (STEP-action in place of "no other
  write"), with a log entry that names 031-06.
- **K2-2. Record format 8** (030-26, section 1). `main` writes format
  9 since 2026-11-27. Proposed: "since 2026-11-19 (record format 8;
  format 9 since 2026-11-27, 031-06)", and a sentence that release
  2026.6 has the steps as 030-38 lists them.
- **K2-3. The dates of the frame.** "at least until release 2026.6"
  (the header and 030's rule), "describes `main` as of 2026-11-23"
  and the last line of section 6. Proposed: the header and the last
  line give the date of the last update against `main`; the rule in
  030's readme and in 030-26 loses "at least until release 2026.6",
  if Frans decides that it holds on.
- **K2-4. Small figures in 030-26, section 4.** "the first 60 to 800"
  is 10 to 800 by `apptraces.sh`; "30 to 200 keys" is 20 to 200.
  Proposed: the two figures corrected.
- **K2-5. The gate's theorems not named.** 217 of 254 are named in
  neither text, and neither says what they are. Proposed: one
  sentence in 030-26, 3.2: of the 254, the page names 37; the others
  are the general forms and steps they are proved from, 50 examples
  and 7 soundness theorems of the checkers.
- **K2-6. 030 has no record of the statements' change of
  2026-11-27.** It is in 031-06 only. Proposed: a line in 030's log
  and map (D0) that names 031-06, the two definitions and the six
  theorems replaced in `Axioms.lean`; and, in 031-06, section 8, one
  line that the restated `StepTx` and `MaintenanceOK` are part of A1
  (e) as Frans decided it, or his word on them if he wants to read
  them first.
- **K2-7. Two script headers.** 028-27's list and the opening of
  `week.sh`'s header name four harnesses that run in both scripts
  (kill-restart, fuzz, unlinkfuzz, harness-soak); `apptraces.sh` is a
  fifth since 030-31 (night small with fixed seeds, week larger with
  the day's; the header's step 9 says so). `night.sh`'s header gives
  211 traces for conformance-day; the run has 215 since 028-51's
  configuration. 030-26 states both rightly. Proposed: a 028 entry
  for the two header lines.
- **K2-8. 030-38 is not a list for `main`.** Its G6, G7, link 11 and
  G8 describe release 2026.6. Proposed: no edit; release 2026.7's
  list, if it gets one (034-02), restates them, and 030-26, section
  1, says until then that 030-38 is of 2026.6.

## K3. Checks on an older commit; rules of upkeep not followed

- **K3-1. `week.sh`'s checks have not run on 028-89.** The newest
  week run is on d6d7ad69; 028-89 changed the Core's reclaim on
  2026-11-30, and UA-3 the app E5Threads (section 1.3). Proposed: a
  week run on `main` before release 2026.7, as AGENTS.md asks of
  every release; no entry needed if 031's plan has it.
- **K3-2. jcstress has not run since release 2026.6.** By hand, before
  a release (item 4). Proposed: its run in 2026.7's checklist
  (034-02 names it).
- **K3-3. 030-26 was not updated with 031-06, 028-51 and record
  format 9** (section 4.6): the rule "in the same change" was
  followed on 2026-11-24 and not after it. Proposed: K2-1 to K2-4 as
  one change of 030-26; and a step in 034-02 or in the landing notes
  of an item that changes a pinned file: "030-26 read against the
  change".
- **K3-4. A pinned file changed one commit before its pin**
  (8837f4b3, then 6dd13845; section 2). `gate.sh` with a base before
  8837f4b3 prints GATE FAILED for it, for as long as that base is
  used; with no base, or a base from 6dd13845 on, it does not.
  Proposed: no rewrite of history; a line in 030's rules or in
  `gate.sh`'s header that names the commit as known, and the gate's
  bases taken from 6dd13845 or later; a 028 entry if the gate should
  accept a pin in the next commit of the same branch.


# What was not checked

- Whether the proved statements say what 030-26 claims, sentence by
  sentence, in sections 2.1 to 2.7: the other parts of 030-41. Section
  2.5 was read only where the pinned changes reach it.
- That the restated `StepTx` and `MaintenanceOK` are the right model
  of Java's records since 031-06: read as definitions, not compared
  with `Reclaim.java`.
- No script, test, build or gate was run, but `pins.sh`. The gate's
  result is its output's; that the run was on d2cdada7 is from its
  clone's HEAD.
- The night and week reports were read in their report files and in
  the step outputs of level1 to level4, before-commit, transcheck,
  count-gates, apptraces, conformance-medium, contract-medium,
  pecmp-medium, conformance-day, contract-day, and the week run's
  apptraces-week, conformance-large and large-reclaim. The logs under
  them were not read.
- That each named unit test ran: the unit log gives a count (1,786
  tests), not names. Read instead: each is an annotated static method
  of a class of the unit group's packages.
- `timing.sh` and its reports, `count-gates.sh`'s gates one by one,
  `apps.sh` and the apps added since the tag (031-02, 031-08), beyond
  that their steps passed in the week run.
- The changes since the tag to the harnesses' Java (TraceExport,
  InterruptStress, RestartInvariance, CountGates, LargeReclaimRun,
  AppRecord) were listed, not reviewed.
- 028-27 was read for its list of pairs only. `README.md`,
  `lean/README.md` and the release notes, which also carry counts,
  were not compared with `main`.
