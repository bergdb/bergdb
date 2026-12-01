036-01. Fix: six of the lead skill's watchdog tests fail
========================================================

Status: open. Kind: Fix. Frans: none.
Created 2026-12-01 by Frans Lundberg.

What: `items/013-ai-work/04-lead/skill/test/run.sh` prints LEAD TESTS
FAILED: 6 on `main` (2026-12-01, 06:33, twice, and the same on
`47b81c08`, the commit before the day's change to the skill's text).
The six are the watchdog's tests of the STOP file: "STOP removed when
the limit is raised", "no STOP file after the raise", "STOP written
again at the old limit", "STOP removed at the week's reset", and the
two counts of "STOP written" and "STOP removed" in `watchdog.log` (2
lines each, not 3). The tests of `usage.sh` and `status.sh` pass.

Why: the watchdog's STOP is what stops a lead's agents at the usage
limit (013-04). Either the watchdog no longer removes and rewrites STOP
as the test expects, or the test depends on something that changed (it
runs in real time, in rounds of 1 s; the run was on the morning after a
week's reset, with the week at 1 %).

Frans: none.

Done when: the cause is known and written here; the test passes, by a
fix of `watchdog.sh` or of the test; if the watchdog was at fault, the
entry says since when and what a lead could have missed.

First step: run `test/run.sh` and read its temporary state directory's
`watchdog.log` against the steps of the failing tests.


Log
---

2026-12-01. Registered by lead-1130, which ran the test after a change
of wording in the skill's text; the failures do not come from that
change.
