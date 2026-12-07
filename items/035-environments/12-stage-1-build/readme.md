# 035-12. Stage 1 of 035-10: the build's record

Created 2026-12-07 by Frans Lundberg. Status: open.

The record of the build of 035-10's stage 1, which Frans chose on
2026-12-07 (035-10, section 10): the weak provider's contract with
`cutTail`, the record's check as record format 10, a start that takes
the whole records, drops the tail and appends nothing, and
`FileStream`'s new file at a cut. The design is 035-11; the steps are
035-10's section 8.

Stage 1 is not on `main`. It is built on local branches that are not
pushed, and no code of it lands on `main` without Frans's word. This
directory is on `main` so that the record has a place; a step's file
arrives with its branch.


## 1. What the record holds

* **One file a step**, `step-N.md` for step N of 035-10's section 8:
  what was built, the classes changed, the tests and their runner, the
  gate's lines, what was found, and what is left.
* **The branches**, here, with the step each holds and its state.
* **What is done and what is left** of stage 1 as a whole, kept
  current when a branch is merged into the stage's branch.


## 2. The branches

* `035-s1-design`: 035-11, the design, and step 1's texts. In work
  since 2026-12-07.
* `035-s1-tail-model`: step 2, the tail's model: `cutTail` in the
  provider's interface, the test provider for `MemoryStream` and,
  through `FileStreamIo`, for `FileStream`. In work since 2026-12-07.
* `035-s1-tests-inventory`: the inventory for step 6,
  `step-6-inventory.md`: each crash and recovery test of today with
  its fate under stage 1, and a split into packages. In work since
  2026-12-07.

Steps 3 to 6 and 9 get their branches from 035-11's packages.


## 3. Done, and left

Nothing is done yet. Left: every step of 035-10's section 8, with its
gates (section 8's last paragraph): `before-commit.sh` at each step;
`level2.sh` to `level4.sh`, the contract's gate and the applications at
steps 5 and 6; a review of the change; then `night.sh`, `week.sh` and
`timing.sh`.


## Log

2026-12-07. Created by lead-1207 (006-39), with Frans's choice of
stage 1.
