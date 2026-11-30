# 006-38 Day work, 30 November 2026

Created 2026-11-30 by Frans Lundberg. Status: open. The plan for the
lead's day of 2026-11-30 (lead-1130), a Monday: the decisions, the
progress and the outcome. The way of working is 013-04's (the lead).


## 1. The request

* lead-1130 took over from lead-1127 at 09:24 (006-37 closed,
  `d0c1c7be`). Nothing ran; `main` clean. The final code of the
  weekend, `d6d7ad69`: `NIGHT OK`, `WEEK OK`; `TIMING OK` on
  `78b05863`.
* Open from 006-37 (section 4, "Open now"): 028-75 with 028-89,
  028-77 and 028-78, UB-2, UA-3, the theme's wording for 2026.7, P2's
  text in 010.
* Frans has an hour for decisions in the morning; the lead works
  unattended for the rest of the day.


## 2. Decisions

Frans, 2026-11-30:

* The weekly limit is 99 % until the week's reset at 22:00 (09:30).
* No large decision today: the storage model and the stream format
  (028-77, 028-78, 035-03) wait (09:45).
* 028-75: no data added to every record to keep a state (09:45). So
  (c1), (c2) and (c3), which carry the live bytes or counts in each
  record, are not taken now.
* 028-75: a `maintain()` call that rewrites the live data does what it
  is for; the calls need not stop; `maintain()` gives the application
  no feedback on how much work is needed or how useful a call was
  (09:52).
* No runtime state stored in each record, for performance and
  simplicity; the deterministic stream (P2) stays. State in memory
  that is not deterministic, which the application can query, is
  allowed: for example how much of the stream kept is waste
  (unreachable nodes), for the application to decide whether to call
  `maintain()` (10:37).
* The waste figure becomes a new entry, 028-92, in 028 for now (it may
  move to 017 or elsewhere), and goes into the Core API first, which
  may change faster than the Pub API (10:44).
* 028-92: storing the figure, or what it needs, in the meta block is
  an option; its overhead is limited and well known (11:23; noted in
  the entry).
* UB-2 (031-08, part B): the README's "One stream" names the two
  cases not covered, in Frans's words: the creation's random ID, and the
  Pub API's index creation or deletion on a thread of their own (11:32).
* The database's random ID: good as it is for now; the possibility of
  making the creation deterministic, or at least of not hiding it, is
  kept in 017-07, section 7 (11:37).
* UA-3 (031-08, part A): (a), the Javadoc of `rw()` says that an action
  that runs longer than the retain duration may make `rw()` throw
  LookupTimeNotAvailableException, nothing written; no entry for (b).
  `maintain()` must not be called inside `rw()`; the tests that do so
  are removed. The code of an action is to be conservative and
  limited: BergDB's transactions are code only, with no language of
  their own, so the application keeps restrictions that the database
  cannot enforce; arbitrary code in a transaction is not supported
  (11:49).
* That decision is fundamental, a limitation of what the database can
  enforce: rule R7 of 010-04, and the Javadoc (11:53).
* The theme of 2026.7: **settled foundations**: the big things settled,
  measured, documented, proven and well tested, with no known bugs;
  minor things stay open, and the stream format may still change
  (12:07; 031's readme).

The lead:

* 028-89 is open with no decision needed (an investigation, no format
  change): an agent prototypes its fix (a) and measures it with
  028-65's sweep (class 1, 10:30).
* 028-92's design to an agent: what is counted, how exact after a
  restart, the cost, the method's form; options and a recommendation
  in the entry, no code on `main` (10:50).


## 3. Progress

* 09:24 lead-1130 started; lead-1127 closed at 09:25 (006-37's
  Outcome, `d0c1c7be`).
* 10:30 006-38 made (`b97b9e33`). An agent (Opus xhigh) on 028-89 in
  a clone, branch `028-89`.
* 10:50 028-92 registered (`408cd4eb`); an agent (Opus xhigh) writes
  its design.
* 10:57 lead-1127's run data: the unlanded commits of 17 clones kept
  as bundles in the lead's state directory; the deletion of the clones
  (about 70 GB) and of s1's kept app data was refused by the session's
  permission mode; left for Frans.
* 11:08 028-89 built on its branch (`7817c198`, documents `fc596f50`):
  `maintain()`'s pass begins once the take before it has reached the
  stream's last record. 028-65's sweep: the stream kept against the
  live bytes at most 2.04 (`main`: 6.60) of 486 idle runs, 1.73 (6.19)
  of the live runs; RB-007's HoleProbe 20,408 bytes (208,584).
  `BEFORE COMMIT OK`, `LEVEL 3 OK`, `COUNT GATES OK` (g5). A review by
  Codex before it lands (11:12).
* 11:13 028-92's design (section "Design" of the entry):
  `getStreamSpace()` returning `StreamSpace` (kept, live, exact or a
  lower bound, waste); the live bytes counted by the writer, exact
  where complete, a lower bound from a restart to the next cut; a
  prototype on a branch matched an exact walk to the byte and wrote
  the same stream as `main`. The design landed; the prototype's code
  did not. For Frans: the form and name, (r1) or (r2), the figure
  after a restart, the release.


## 4. Waiting for Frans

* **028-75 for 2026.7.** Proposed (09:52): 2026.7 keeps the rule as it
  is (028-75's option (a)): the Javadoc of `maintain(int budget)` and
  027-13 say that a call after any write of the application's begins a
  pass that rewrites the live data, so that the calls are worth making
  after deletes or overwrites of much data, not after each small
  write. In the measured case the calls rewrote 4.4 MB (20,000 keys)
  and 31.9 MB (100,000 keys) after a put of a byte, and the stream
  kept stayed the same. (c), or a feedback of `maintain()` (the public
  API), waits for the storage-model work. Default: the documents
  written and landed after the gate, at 11:30.
* **028-92: the waste figure's method**, from the design (028-92,
  section "Design"): recommended `getStreamSpace()` and `StreamSpace`
  (f3), the old value's size read when not in memory (r1), a lower
  bound from a restart to the next cut (a); the release.
* Still open from 006-37: 028-77, 028-78 (with 035-03),
  P2's text in 010.


## Outcome

(Written when the plan closes.)
