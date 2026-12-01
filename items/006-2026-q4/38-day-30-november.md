# 006-38 Day work, 30 November 2026

Created 2026-11-30 by Frans Lundberg. Status: done (closed 2026-12-01). The plan for the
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
* 028-75 is done: (a) documented for 2026.7; what is left of (c) goes
  to 028-92 (feedback to the application on the waste) and 028-77 (the
  storage model), with a pointer in each (12:23).
* 028-92 is parked until the storage model is decided, not in 2026.7;
  its design and the prototype's branch stay (12:24).
* The storage model (035-03, with 028-77 and 028-78) is in 2026.7, as
  part of the release's foundations. 035-03's review is directed by
  Frans; the lead helps. Its first step is 035-04, a thorough reading
  of Pillai et al., "All File Systems Are Not Created Equal" (OSDI
  2014), and how it applies to BergDB (12:31).
* P2's text in 010 waits for the storage model: its draft names the
  fault that the storage may leave, which 028-77 decides; it goes into
  010 once the storage model is settled, in 2026.7 (12:33).
* 2026.7's "ready to leave" checklist waits until the storage model is
  settled, as the storage model may change what 2026.7 holds (12:36).
* lead-1127's run data: Frans deletes it himself (12:38).
* The storage model's discussion continues in a session of its own,
  directed by Frans; it reports its files to the lead for landing
  (13:38).
* More reading for 035-03, with the week's remaining allowance: a
  reading each of Rebello et al., ATC 2020 (fsync failures),
  Alagappan et al., FAST 2018 (protocol-aware recovery) and Mohan et
  al., OSDI 2018 (CrashMonkey), and a survey of how other append-only
  logs tell real records from other bytes at their end (15:19).
* More unattended work with the week's remaining allowance: the
  Javadoc, which is too long in places and not consolidated (18:14):
  the Pub API's, and the Core API's too if the time before 21:50 and
  the allowance permit (18:19).
* The consolidated Javadoc lands: 028-94 and 028-95, committed and
  pushed (19:45).
* A "keep it true" audit of the proofs (030's first aim): 030-26 and
  the guarantees G1 to G14 against `main`, with the gate; several
  Fable agents may run until 21:55 (19:54).
* A new todo list, 036-todo, continues 028, whose numbers ran out at
  028-98; 028's six open entries are finished in 028 (2026-12-01,
  06:27).

The lead:

* 028-89 is open with no decision needed (an investigation, no format
  change): an agent prototypes its fix (a) and measures it with
  028-65's sweep (class 1, 10:30).
* 028-92's design to an agent: what is counted, how exact after a
  restart, the cost, the method's form; options and a recommendation
  in the entry, no code on `main` (10:50).
* 028-75's documents, (a) for 2026.7: went ahead by default at 11:30,
  after 028-89 landed, as both change 027-13 (11:33).
* `testWarmupBeforeTheLock` failed once in a gate under load (11:47): a
  possible break of P2, so priority 1; an agent (Opus xhigh) reproduces
  and bisects it (class 1). It was a test bug: 028-93.
* 2026.7's "ready to leave" checklist, proposed by default at 13:00
  (class 2); held by Frans until the storage model is settled (12:36): a
  draft in 031, one section for each word of the theme (settled,
  measured, documented, proven, well tested, no known bugs), each with
  what `main` shows today and what is missing: the open 028 bugs; a
  coverage report of the tests that gate; 027, the Javadoc and the
  README checked against the code; each decision that waits for Frans,
  with its options and why it waits; a page to start from after months
  away. Written by an agent (Opus xhigh) in a clone; its scope is
  Frans's to decide.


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
* 11:17 Codex's review of 028-89: nothing above S3; its two S3 (M1's
  second condition untested, the restart tests comparing lengths only)
  fixed on the branch (`ff76bc5b`).
* 11:33 UB-2: the README's "One stream" in Frans's words (`a32eaa8e`,
  `50732f4a`); the database ID in 017-07, section 7 (`fb192cf2`).
* 11:41 028-89 landed (`7817c198`, `ff76bc5b`; `f736274b`), BEFORE
  COMMIT OK on the rebased tree. `night.sh` started at 11:40 on
  `f736274b`.
* 11:52 028-75's documents landed (`38d9dfb4`): the Javadoc of
  `maintain(int budget)`, 027-13, `releases/next.md`.
* 11:56 R7 in 010-04 (`c34eae29`).
* 12:02 UA-3 landed (`0a804649`, `726befec`, `98113a4f`): the Javadoc of
  `rw()` and of the action's types, R7 cited; no test calls
  `maintain()` inside `rw()`. BEFORE COMMIT OK, the Pub API's Javadoc
  checked, the e apps' quick run OK.
* 12:08 The theme of 2026.7 in 031 (`fbe46e51`).
* 12:10 028-93 landed (`54604267`): `testWarmupBeforeTheLock` compared
  where the storage begins, which the write buffer's timing decides
  (11 failures in 840 runs before 028-89, 2 in 900 after); the bytes
  from the first available position were the same in every run, so P2
  holds. The test compares those bytes now, and a new test forces the
  case. BEFORE COMMIT OK on the rebased tree.
* 12:23 to 12:38 Frans went through the open decisions (section 2):
  028-75 closed, 028-92 parked, the storage model in 2026.7 with P2's
  text and the checklist after it, lead-1127's run data his to delete.
* 12:34 An agent (Opus xhigh) on 035-04, the reading of the paper, in a
  clone, branch `035-04`.
* 12:52 035-04 landed (`f1c2b9c7`): the paper read in full and BergDB's
  code mapped to it; twelve findings, ten open questions for 035-03
  (its section 5), no recommendation. For Frans to read.
* 14:56 `night.sh` on `f736274b` (028-89 landed): `NIGHT OK`, 188
  minutes.
* 15:20 Four agents (Opus xhigh), each in a clone, on the readings for
  035-03: 035-06 (Rebello et al.), 035-07 (Alagappan et al.), 035-08
  (Mohan et al.), 035-09 (the survey of log tails).
* 15:24 035-05 landed: storage units, a concept for 035-03, written in
  the storage model's session at Frans's request: the stream appended
  in units of whole transactions, each forced before its append
  returns. Nothing decided.
* 15:37 035-06 landed (`b3162e35`): the reading of Rebello et al.; ten
  findings, ten open questions for 035-03 (its section 5), no
  recommendation. Among them: BergDB makes no force again after a
  failed one (read in the code); on ext4 and XFS a restart without a
  reboot can read a failed append from the page cache, which no test
  covers.
* 15:38 035-07 landed: the reading of Alagappan et al.; eleven
  findings, ten open questions for 035-03, no recommendation. Among
  them: a start takes damage at the stream's end as a crash, with no
  error; BergDB's files hold no record apart from an entry that would
  show that it was forced, which is the paper's condition for telling
  a torn entry from a damaged one; the last entry can never be told
  apart, by the paper's own statement.
* 15:40 035-08 landed: the reading of Mohan et al.; eight open
  questions for 035-03, no recommendation. Of the paper's 36 bugs
  (btrfs, F2FS and ext4; none in XFS), where a file system lost what
  an fsync had covered: none lost the forced bytes of a file that was
  only appended to and forced; 2 can hit BergDB's file operations,
  both on btrfs and neither losing stream bytes; 4 are unclear; 30
  need an operation that BergDB never makes.
* 15:42 035-09 landed: the survey of log tails, from each project's
  documents and source code; twelve mechanisms compared, ten open
  questions for 035-03, no recommendation. Among them: every log
  surveyed has a checksum over each record, BergDB one over a part of
  a record; a chain to the record before (SQLite's WAL, etcd,
  PostgreSQL) and a value per file or per use of a file (SQLite's
  salts) are not in BergDB; at the first failing record most take it
  as the log's end, BergDB refuses to start. The four readings that
  Frans asked for at 15:19 are done.
* 16:22 035-10 landed: a proposal of one way forward with storage
  units, written in the storage model's session at Frans's request of
  15:23, from a study of the code by five agents and three reviews of
  the text against the code (two by Codex), using 035-04 and 035-06 to
  035-09. A unit is an append of whole records, at most 8,000,000
  bytes, forced; no mark of a unit in the stream, as P2 excludes bytes
  that timing or durability decide; each record gets a CRC-32C of all
  its bytes in four bytes that are padding and the commit mark today;
  a start takes the whole records and has the provider end the stream
  there, in `FileStream` by a new file, with no truncation. Nothing
  decided: eight decisions for Frans in its section 10.
* 18:20 028-94 registered by the lead (class 1): the Pub API's
  Javadoc consolidated, comments only: each statement of the contract
  in full once, in its home, with an inventory of the statements
  before and after. An agent (Opus xhigh) in a clone, branch
  `028-94-javadoc-pub`; an independent review after it. It does not
  land unattended: the branch is for Frans to read.
* 18:24 028-95 registered by the lead: the same for the Core API's
  Javadoc (the public types of `bergdb.core` that code outside the
  package calls; the internals' comments are not changed), by a second
  agent (Opus xhigh) in a clone of its own, branch
  `028-95-javadoc-core`, at the same time, as the files are disjoint.
* 19:35 028-94 and 028-95 built, each on its branch, not landed
  (`028-94-javadoc-pub` at `f4c518ff`, from `214ee9bf`;
  `028-95-javadoc-core` at `f1162319`, from `d5270cc8`; local branches,
  not pushed). Each in a first pass (each statement of the contract
  once, in its home), a second, bolder pass in commits of its own
  (fewer words; in the Pub API the rules that span types moved from
  `Database`'s and `Connection`'s class comments to the package's
  guide), and the fixes of the reviews. The Pub API: 3,507 Javadoc
  lines in the Java files to 3,089, `Database.java` 700 to 492, the
  guide (`package.html`) 480 lines to 689. The Core API (the public
  types that code outside `bergdb.core` calls): 1,779 to about 1,710;
  its Javadoc is dense more than repeated. To shorten either further
  is to move text on the internals and the measured figures to items:
  each entry lists the candidates. Three independent reviews (one of
  the Core API's branch, one of each pass of the Pub API's), each of
  every hunk, and a verification of the fixes: no statement lost; five
  changes of meaning (the Core API one, the Pub API four, three of
  the five from the second passes) and about twenty smaller flaws,
  all fixed on the branches. Comments only: the class files of the
  whole tree are the same before and after, by each reviewer's own
  compile. Gates on each branch and on `main` with both merged (no
  conflict): `BEFORE COMMIT OK`, `JAVADOC PUB OK`. For Frans: to read
  the branches and decide what lands (the first pass alone, or both);
  three statements changed to what the code supports (028-94's F-D-1,
  F-B-1, F-C-1); the lists of text that could move to an item.
* 19:55 028-94 and 028-95 landed at Frans's word (19:45), both passes
  with the reviews' fixes, the Pub API's branch first; with them one
  comment line of `Db.java` and one line of 027-14 that cited a section
  moved to the guide. `JAVADOC PUB OK` and `BEFORE COMMIT OK` on the
  combined tree. Both entries done.
* 19:57 030-41 started: the audit in four parts, each by an agent
  (Fable high) in a clone: reclaim and maintain; the writer, the reads
  and the bounds; crashes, restarts and eviction; and the checks, the
  pinned statements and `lean/` since the tag of 2026.6. An audit, not
  a repair: no change to `java/`, `lean/`, 030-26 or 030-38. The
  proofs' gate (`lean/contract/gate.sh`) runs on `main` beside it.
* 20:15 030-41 landed: the four parts and its readme. The gate on
  `main` at `d2cdada7`: GATE OK (254 theorems on the standard axioms
  only, 144 files pinned). The proofs stand, the model followed the
  code (the step model on 2026-11-27 with 031-06; 028-89 inside the
  model's freedom) and every named check runs and passed. Of 106
  sentences and guarantees judged: 70 hold as stated, 27 with a stale
  text, 6 not covered, 1 in part, 2 cannot be told. Three findings of
  substance: "a crash leaves at most a torn tail" does not hold on
  APFS (035-01, 035-02) and no limit states it; a mixed record passes
  every check (028-67); the dirty-node bound's theorems do not speak
  of the touched nodes of a record that carries a step (since 031-06).
  From it, by the lead (class 1): 028-96 (the dirty count of a record
  with a step: the argument and a unit test, an agent, Fable high),
  028-97 (030-26 brought current with `main`: a draft on a branch for
  Frans, an agent, Fable high) and 028-98 (the gaps in the checks,
  registered).
* 20:36 028-96 landed: Java's admission count covers the nodes that a
  step's touch made dirty and the batch replaced: argued from the
  code, kind of node by kind, and tested by a new unit test
  (`DbTesterDirtyCountStep`, 1.4 s: 1,102 records with a step, the
  largest 389 key nodes, 127 of them touched and replaced, against a
  count of 407; none over). No bug. Left in the entry: the trace check
  C-T8, and a theorem, which is Frans's word. BEFORE COMMIT OK on the
  rebased tree.
* 20:27 028-97 drafted on the branch `028-97-030-26-current`: 24 edits
  of 030-26, the title and the claim's sentence unchanged, the three
  findings of substance as dated facts; a review of the draft by a
  second agent (Fable high) before Frans reads it. Not landed.
* 20:45 028-97's draft reviewed against the code, the Lean files and
  the scripts: no named theorem, method or script wrong; twelve
  points fixed on the branch, among them 2.7 after 028-96 (not proved,
  tested on purpose since 2026-11-30), a finding stated more strongly
  than 028-67 gives, and three unchanged sentences that read stronger
  than the draft. The branch `028-97-030-26-current` (local, not
  pushed) at `c8766816`, on `main` at `e48db475`: for Frans to read.
* 20:50 028-98, items 1 to 4, to an agent (Opus high) in a clone
  (class 1: an open 028 entry that needs no decision, the plan having
  run out): `maintain()` calls in the reclaim stress programs, the
  exporter's counts of each kind of step with a gate in
  `conformance.sh`, the test of M1's second condition reading the
  values after the cut. Test programs and scripts only; a check that
  fails on real behaviour is reported, not weakened.
* 22:00 028-98's items 1 to 4 landed: `ReclaimStress` and
  `ReclaimReaders` call `maintain(budget)`; the exporter counts the
  kinds of reclaim's work and `conformance.sh` requires each in the
  reclaim set (on its five seeds 532 steps in a commit's record, 813
  in a part's, 105 passes begun by `maintain()`, none by M1's second
  condition); the test of M1's second condition reads every value
  after the cut, also after a restart; trace cases with keys of 16 and
  of 147 segments, accepted by the checkers as they are. No new check
  failed on the release's code. On the branch: BEFORE COMMIT OK,
  LEVEL 2 OK, LEVEL 3 OK, LEVEL 4 OK; BEFORE COMMIT OK on the rebased
  tree. Left in the entry: `LargeReclaimRun`, a trace that reaches
  M1's second condition, items 5 to 8.
* 22:00 `night.sh` started on `f503eaeb` (run 2026-11-30-2159), as test
  programs and scripts changed after the day's first run (class 1).
* 01:05 (2026-12-01) `night.sh` on `f503eaeb`: `NIGHT OK`, 186
  minutes, every step ok, with `maintain()` in the reclaim stress
  programs, the gate on the reclaim traces' kinds and the long-key
  traces.
* 06:30 (2026-12-01) 036-todo created, with 028's rules and a short
  log; the items index, 028's readme, the lead's skill and plan
  (013-04) and 034 name the todo list as 036 with 028.


## Summary for Tuesday 2026-12-01 (the lead, 06:00)

**Where 2026.7 stands.** `main` at `f503eaeb` (the code; plan lines
after it): `NIGHT OK` (186 minutes, run 2026-11-30-2159), with
`maintain()` in the reclaim stress programs. The proofs' gate on
`d2cdada7`: GATE OK. `week.sh` and `timing.sh` last ran on the
weekend's code (`d6d7ad69`, `78b05863`), before 028-89. No known bug.
The week's allowance was used to 88 %; the new week is at 0 %.

**Done on 2026-11-30** (the entries hold the details):

* Frans's decisions of the morning built: 028-89 (a pass begins after
  the take; the stream kept at most 2.04 times the live bytes, 6.60
  before), 028-75 closed with its documents, UB-2, UA-3 with R7 of
  010-04, the theme of 2026.7 (settled foundations), 028-93 (a test
  bug, P2 holds), 028-92 designed and parked.
* The storage model, in a session of its own: 035-04 to 035-09 (five
  readings and the concept of storage units) and 035-10, a proposal of
  one way forward.
* The Javadoc of the Pub API and the Core API consolidated, reviewed
  and landed (028-94, 028-95).
* The proof claim audited against `main` (030-41): the proofs stand,
  the model followed the code, 030-26's text is stale; 028-96 (the
  dirty count of a record with a step holds, tested) landed; 028-98's
  items 1 to 4 (the gaps in the checks) landed.

**Went ahead by default:** 028-75's documents (11:30). Nothing else;
2026.7's "ready to leave" checklist, proposed for 13:00, was held by
Frans until the storage model is settled.

**Waits for Frans** (section 4):

* The storage model: the eight decisions of 035-10, section 10. P2's
  text, the checklist, 028-92 and the claim's words on what a crash
  leaves wait on it.
* The proof claim: whether his choice A1 (e) of 031-06 covers the
  restated statement of 2026-11-27; the draft of 030-26 on the local
  branch `028-97-030-26-current`, to read.
* The Javadoc: three statements changed to what the code supports, and
  whether the listed text moves to items; no hurry.

**Proposed next:** the decisions of 035-10 first, as most else waits
on them; 028-97's draft read and landed; `week.sh` on `main` (its
checks have not run on 028-89 or on the stress programs' `maintain()`
calls; class 1, the lead starts it when Frans says the machine is
free for six hours); then 028-98's items 5, 7 and 8.


## 4. Waiting for Frans

* **The storage model** (035-03, with 028-77 and 028-78), in 2026.7:
  directed by Frans, in a session of its own; 035-04 read; 035-05,
  the concept of storage units, written; the readings 035-06 to 035-09
  written, for Frans to read; 035-10, a proposal of one way forward
  with storage units, written, with eight decisions for Frans in its
  section 10: the atom in the bytes (the record, with P2 as it is, or
  a unit marked in the stream); how a start ends the stream before a
  tail (028-77, and 028-67's C2); the largest append, 8,000,000 bytes;
  the record's check (a record format 10); per-append forcing off
  removed; a cut reported to the application; 028-78; and when (stage
  1 in 2026.7 or after it).
  Waiting on it: P2's text in 010, 2026.7's "ready to leave" checklist,
  and 028-92 (after 2026.7).
* **The Javadoc's consolidation** (028-94, the Pub API; 028-95, the
  Core API), landed: to look at when there is time, the three
  statements that 028-94 changed to what the code supports (its
  F-D-1, F-B-1 and F-C-1, each confirmed against the code by a
  review), and whether the text that each entry lists moves from the
  Javadoc to items.
* **The proof claim** (030-41): whether Frans's choice A1 (e) of
  031-06, section 8, covers the restated statement of 2026-11-27
  (`StepTx`, `MaintenanceOK`), as a statement changes only on his
  word; the draft of 030-26 current with `main` (028-97, on a branch),
  to read; and, with the storage model, how the claim speaks of what
  a crash leaves.


## Outcome (lead-1130, closed 2026-12-01 06:40)

Frans pauses the work on BergDB for one to two weeks (2026-12-01,
06:33); lead-1130 closes with it. The summary above is the state.

* `main` at `f503eaeb` for the code: `NIGHT OK`; the proofs' gate GATE
  OK; no known bug. Nothing runs; no agent, no clone holds unlanded
  work.
* One local branch, not pushed: `028-97-030-26-current`, the draft of
  030-26 current with `main`, for Frans to read.
* Open for Frans, section 4: the eight decisions of 035-10; his word
  on the restated statement of 2026-11-27 and the draft of 030-26; the
  Javadoc's three wordings.
* For the next lead: `week.sh` on `main` (not run since 028-89);
  028-98's items 5, 7 and 8; 036-01 (the lead skill's watchdog tests
  fail, registered 2026-12-01). New todo entries are 036's.
