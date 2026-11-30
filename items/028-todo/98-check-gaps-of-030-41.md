028-98. Implement: the gaps in the checks that the audit 030-41 found
=====================================================================

Status: open. Kind: Implement. Frans: none.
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


Log
---

2026-11-30. Registered by lead-1130 from the audit 030-41.
