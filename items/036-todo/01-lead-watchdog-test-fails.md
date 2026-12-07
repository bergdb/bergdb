036-01. Fix: six of the lead skill's watchdog tests fail
========================================================

Status: done (2026-12-07): a test bug, not a watchdog bug; the test's
limit file had a fixed week, which ended 2026-11-30 22:00; the
watchdog's part of the test now takes its weeks from the clock; on the
branch `036-01`.
Kind: Fix. Frans: none.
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


Cause
-----

The test, not the watchdog. `usage.sh` and `status.sh` are tested at
a fixed time (`$LEAD_NOW`), the watchdog in real time: `watchdog.sh`
calls `usage.sh` without `$LEAD_NOW`, so `usage.sh` reads the real
clock. The step "STOP removed when the limit is raised" writes a limit
file of 60 % with `week_resets` the test's constant `RESET`,
2026-11-30T21:00:00+00:00 (Monday 30 November, 22:00 in Stockholm).
`usage.sh` ignores a limit whose `week_resets` has passed ("limit 60 %
of an earlier week ignored", 013-04), as it should; from 2026-11-30
22:00 on, the raised limit was ignored, the level stayed `stop` at
50 %, and the watchdog kept STOP. The run of 2026-12-07 shows it: after
the raise, `watchdog.log` has 13 rounds of "usage=week 50 %, limit
50 %: stop", and STOP goes only when the canned week drops to 0 %. The
other five failures follow from that one: STOP is not removed at the
raise, so it is not written again at the old limit, the removal at the
week's reset is the first and not the second, and the totals are 2,
not 3.

The test passed when it was written (2026-11-23 and 24), within the
week of `RESET`; it has failed since 2026-11-30 22:00, and the run of
2026-12-01 06:33 was the first after that moment. The step "STOP
removed at the week's reset" had the same kind of date,
2026-12-07T21:00:00+00:00, which would have ended today at 22:00.

The watchdog was not at fault: it removes and rewrites STOP as 013-04
says, and a lead has missed nothing. The live limit file
(`/Users/f/fl/bench/lead/limit`) is written by `usage.sh -L` with the
current week's reset, which the test's file stood in for.

The fix (`test/run.sh`): the watchdog's part takes `RESET`, a day from
the run, and `NEXT`, eight days from it, from `date -u -v+1d` and
`-v+8d`; the parts of `usage.sh` and `status.sh` keep their fixed time
and dates. `test/run.sh` prints LEAD TESTS OK, twice (2026-12-07), with
its own temporary state directory, limit file and news stand-in;
`/Users/f/fl/bench/lead/`, its limit file and `news.md` were not
touched.


Log
---

2026-12-01. Registered by lead-1130, which ran the test after a change
of wording in the skill's text; the failures do not come from that
change.

2026-12-07. Taken and closed by a subagent of lead-1207: a test bug,
the limit file's fixed week ended 2026-11-30 22:00; `test/run.sh`
fixed, LEAD TESTS OK twice.
