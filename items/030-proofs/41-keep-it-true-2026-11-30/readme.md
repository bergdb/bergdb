# 030-41. Keep it true: the proof claim audited against `main`, 2026-11-30

Created 2026-11-30 by Frans Lundberg. Status: done (the audit); its
findings are open in 028-96, 028-97 and 028-98, and in the storage
model (035-03).

An audit of 030-26, "BergDB's core algorithms are proved", and of the
guarantees G1 to G14 of release 2026.6 (030-38), against `main` at
`d2cdada7`, at Frans's word (2026-11-30). 030's first aim since
2026-11-20 is "keep it true": 030-26 stays current with `main`, and the
proofs change with the code. Since the tag `release-2026.6` (2026-11-23)
77 commits changed the Core's Java and 18 files of `lean/` changed, in
the work on release 2026.7 (031); the claim had not been set against
`main` as a whole since.

It is an audit, not a repair: no file of `java/` or `lean/`, no
statement, and neither 030-26 nor 030-38 was changed. Each part read
the code, the Lean files, the scripts and the reports of the last
runs; nothing was run but the gate and `pins.sh`.


## 1. In short

* **The proofs stand.** `lean/contract/gate.sh` on `main` at `d2cdada7`:
  GATE OK. The build passes; no `sorry`, `admit`, `native_decide` or
  axiom; 254 theorems on the standard axioms only; 123 files in the
  main theorems' closure, 144 pinned, the hashes right.
* **The model followed the code.** Reclaim's step model was changed
  with Java on 2026-11-27, when "one record an action" landed (031-06):
  `StepTx` without its fourth conjunct and its index, `MaintenanceOK`
  for each operation, the step check C-STEP with the copy marks. No
  file of the writer, the reads, recovery, restarts or eviction changed
  in `lean/` since the tag, and none needed to. 028-89 of 2026-11-30
  (when a pass that `maintain()` begins starts) needed no change: the
  model leaves both the time a pass begins and how far a take goes
  free (part 1).
* **The checks run.** Every check that 030-26, section 5, names runs
  where the text says and passed: the night run of 2026-11-30 (on
  `f736274b`, 21 steps) and the week run of 2026-11-29 (on `d6d7ad69`,
  14 steps); the pins' step passed in all 11 night runs since
  2026-11-23 (part 4).
* **The text did not follow.** 030-26 was last changed on 2026-11-24.
  Of 106 sentences and guarantees judged in parts 1 to 3: 70 hold as
  stated, 27 hold with a stale text, 6 are not covered, 1 holds in
  part, 2 cannot be told.
* **Three findings of substance** (section 2), none a fallen theorem:
  the claim's assumption of what a crash leaves is known not to hold
  on APFS (035-01, 035-02); a mixed record passes every check
  (028-67); and the dirty-node bound's theorems do not speak of the
  touched nodes of a record that carries a step (since 031-06).


## 2. The findings of substance

1. **"A crash leaves at most a torn tail"** (030-26, sections 1 and 4,
   "The platform", and section 5, item 3; G12) does not hold on APFS
   after a kill of the process with hard sync, the default: zeros
   within the file's length (035-01), which `main` cuts up to 8 MB
   (028-60) and release 2026.6 refuses; and a deleted file's bytes
   (035-02), which a start refuses until a person cuts the stream
   (028-67). The model's crash relation is a prefix of whole records
   and its start never refuses; the theorems hold of that model. No
   limit of 030-26 states the difference. Part 3, K1.1. It is the
   question of the storage model (035-03, 028-77), which is in release
   2026.7 and directed by Frans; the claim's words follow his
   decisions there.
2. **A record with its own header and another file's later nodes
   passes every check** of a start (028-67, "Found, not covered by
   C3"; held for 028-77). Not stated as a limit beside G1 and G13.
   Part 3, K1.2. With finding 1.
3. **The dirty-node bound and a record that carries a step** (030-26,
   section 2.7; G9). The theorems bound the key nodes that PE writes.
   Since 031-06 a user's commit can carry a reclaim step, and its
   record's got-dirty set then also holds the touched nodes that the
   batch replaced. Neither the trace check C-T8 nor `DbTesterDirtyCount`
   counts them. No count is known to be passed, and by a reading of
   the code Java's admission count covers them; that is neither proved
   nor tested. If the count were too low, the database would fail
   after the go point, nothing written. Part 2, K1-1. Investigated in
   028-96.

One point for Frans's word (parts 1, 2 and 4): the statement change of
2026-11-27 (`StepTx`, `MaintenanceOK`; five pinned files) is recorded
only in 031-06, under his choice A1 (e) of its section 8, whose named
cost is "the contract model of a step to restate". No line records his
word on the restated statement itself, and 030 has no record of the
change. A statement changes only on Frans's word (030, "The rules").


## 3. The stale text, by kind

Each is listed in its part with the sentence, the evidence and a
proposed edit. 028-97 drafts the edits of 030-26 on a branch, for Frans
to read. 030-38 is the record of release 2026.6 and is not edited; the
list of guarantees for 2026.7 is not yet written.

* **Reclaim's steps** (030-26, sections 2.5 and 4, item 11; G6, G7):
  the text describes the step model of 2026.6, "a small transaction"
  that "puts no other key and deletes none". On `main` a step rides in
  an action's record. A new tested link, the copy marks and the
  unmarked operations being the action as submitted (C-STEP's
  STEP-action), is not in section 5 (parts 1, 2 and 4).
* **What a record holds** (section 1, G1): "exactly the transaction's
  puts and deletes"; a commit's record also holds reclaim's copies,
  row and table, by `record_preserves_users` (proved) and STEP-action
  (tested) (part 2).
* **Admission** (section 2.7, G8): 7/8 of the record limit for the
  action and 15/16 for the record, a smaller step in place of a
  refusal, `Db.checkTakeable` after the go point; four new argued
  links since `cdd3a541`; "500 operations" and "keys of at most 111
  bytes" are the action's limits, not the record's (part 2).
* **A start** (section 2.3): it first decides what the stream is and
  may refuse; the storage is no longer "appended to and never
  changed", as the zero-tail cut truncates the last file; durability
  also rests on 028-66's rule for a gap in the files. The tests of the
  new start paths are not in section 5. None of 028-60, 028-66,
  028-67, 028-70, 028-79 to 028-81, 028-88 and 028-90 updated 030-26
  (part 3).
* **Figures and dates**: record format 8 is 9 since 2026-11-27; "as of
  2026-11-23"; trace sizes ("30 to 200 keys" is 20 to 200; "first 60
  to 800" is 10 to 800); 217 of the gate's 254 theorems are named in
  neither text and their kind is not said (parts 2 and 4).
* **Limits not stated**: 028-74's `currentTime()` limit and R7 of
  010-04; the kills run on F53 only; a failed force is untested
  (035-06) (parts 2 and 3).


## 4. The checks: gaps

Collected in 028-98.

* `ReclaimStress`, `ReclaimReaders` and `LargeReclaimRun` never call
  `maintain()`; its parts are reached by the `maint` traces,
  `InterruptStress`, unit tests and the apps (part 1).
* `conformance.sh` has no gate that the reclaim set holds a step in a
  commit's record, one in a part's, and a pass; the exporter does not
  count passes begun by `maintain()`, so it cannot be told whether the
  night's traces hold one (part 1).
* The second condition for beginning a pass (028-89) is reached only
  by one unit test with a hook, which reads no values after the cut
  (part 1).
* No trace has a key of more than five segments: L2's 16 and L9's 147
  segments are reached by unit tests only; `level2.sh` alone runs the
  contract checker on sets with no copy (part 2).
* `kill-restart.sh` runs on F53 only and does not report a zero tail;
  `flush-order.sh` is run by hand only; no test covers a failed force
  followed by a restart (part 3).
* The checks that only `week.sh` runs have not run on 028-89's change
  to the Core; jcstress last ran for release 2026.6 (part 4).
* `8837f4b3` changed five pinned files one commit before the pin file
  (`6dd13845`, merged as one): `gate.sh` with the tag as its base
  would fail its per-commit check, though the statements and the pin
  agree on `main` (parts 2 and 4).


## 5. The parts

Each by an agent (Fable, high effort) of lead-1130 on 2026-11-30, in a
clone, against `main` at `d2cdada7`; each says what it did not check.

* [part 1](part-1-reclaim.md): reclaim and `maintain()`. 27 verdicts:
  16 hold as stated, 10 with a stale text, 1 cannot be told.
* [part 2](part-2-writer.md): the writer, the reads, admitted
  transactions and the dirty-node bound. 44 verdicts: 30 hold as
  stated, 11 with a stale text, 2 not covered since 031-06 (one
  cause), 1 in part.
* [part 3](part-3-crashes.md): crash recovery, restarts, eviction and
  the storage's assumptions. 35 verdicts: 24 hold as stated, 6 with a
  stale text, 4 not covered since 035-01 and 035-02, 1 cannot be told.
* [part 4](part-4-checks.md): the checks of the tested assumptions,
  the pins, `lean/` since the tag and the claim's frame, with the
  gate's result.


## 6. What follows

* **028-96**: the dirty count of a record with a step: the argument
  from the code and a unit test; a theorem only on Frans's word.
* **028-97**: 030-26 brought current with `main`: a draft on a branch,
  for Frans to read; the three findings of substance stated as dated
  facts, the claim's own words unchanged.
* **028-98**: the gaps of section 4.
* **For Frans**: whether his choice A1 (e) of 031-06 covers the
  restated statement of 2026-11-27; and, with the storage model, how
  the claim speaks of what a crash leaves.


## Log

2026-11-30. The audit made at Frans's word, in four parts by four
agents of lead-1130, with the gate run on `main` at `d2cdada7` (GATE
OK). 028-96, 028-97 and 028-98 registered from it.
