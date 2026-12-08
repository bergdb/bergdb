036-todo
========

Created 2026-12-01 by Frans Lundberg. Status: open.

Simple tasks on BergDB: faults to fix, things to investigate, decisions
to prepare, changes to make, each done and closed in about a day, mostly
by an AI agent, often unattended. Each entry is a subitem with its own
ID. The list is not tied to a release: an entry names no release, and a
release item decides which entries its release takes.

It continues 028-todo, whose numbers ran out at 028-98 (Frans,
2026-12-01), and takes every new todo entry from 2026-12-01. 028's
entries stay where they are and keep their IDs; its six open entries
(028-34, 028-67, 028-77, 028-78, 028-92 and 028-98) are finished there,
and 028's own Open table lists them. The earlier lists, 019 and 021,
have no open entry.


Rules
=====

As 028's, with the log kept short.

What goes where
---------------

* **Here**: a task with a clear "Done when" that one agent can finish
  and close in about a day, its gates included, needing from Frans at
  most a choice between options written in the entry.
* **A release item** (such as 031): the release's plan and scope, its
  decisions, and subitems for the bigger work: designs, studies,
  features that may or may not be included, work that needs Frans's
  thinking or several steps. It lists the todo entries its release
  takes, by ID.
* **017-07, "To consider"**: an idea that Frans may consider some day.
* **017-long-term**: open-ended, long-term and strategy topics with no
  fixed "Done when" (017's rules).
* **006-2026-q4**: small work done at once at Frans's request, such as
  a summary or a review.
* An entry that turns out larger moves to an item of its own, or to a
  release item's subitems; its row moves to Closed with status moved,
  and its file stays with a link to where the work went.


Entries
-------

* An entry is a file `nn-short-name.md`, or a directory
  `nn-short-name/` with a `readme.md` when it has scripts or results:

      036-nn. Fix: a short title
      ==========================

      Status: open. Kind: Fix. Frans: none.
      Created 2026-12-01 by Frans Lundberg.

      What: the fault or the task, and where it is.

      Why: what goes wrong, or what it is for; the source.

      Frans: none; or the questions; or the options, each in full.

      Done when: the test, the gate, the measurement or the decision
      that closes it.

      First step: what an agent does first.


      Log
      ---

      2026-12-01. Registered by <session or Frans>.

* Kind: Fix, Investigate, Decide, Implement, Measure.
* `Frans:` says what the entry needs from him: `none` (an agent does it
  all), `answers` (questions in the entry), or `decision` (options in
  full with a recommendation). His answer goes into the entry's log,
  with date and time, as a decision (AGENTS.md, "Public repository").
* An agent or a lead may take an open entry without asking: it sets the
  status to `in progress` and names its session in the log; if it stops
  before the entry is done, it writes a State note.
* Entries are numbered 036-01 to 036-99, the next after the highest
  issued; while a lead runs (013-04), a session asks it for the number.
  When the numbers run out, a new todo item continues the list.
* **The log below is short**: one line for each entry when it is
  registered and one when it closes, with the result in a clause. The
  details and the history are in the entry's own log.


The list
========

Two tables: what is left to do, and what is closed (newest first). A
subitem's own `Status:` line is the source. 028's open entries are in
028's Open table.


Open
----

| ID | Kind | What | Frans | Status |
|---|---|---|---|---|
| [036-02](02-flush-after-failed-read/readme.md) | Decide | A failed read still writes the buffer | decision | open |
| [036-03](03-build-needs-unzip.md) | Fix | `build.sh` needs `unzip` and does not say so | none | open |


Closed
------

| ID | Kind | What | Frans | Status | Closed |
|---|---|---|---|---|---|
| [036-01](01-lead-watchdog-test-fails.md) | Fix | The watchdog's tests failed: the test's limit file had a fixed week | none | done | 2026-12-07 |


Log
===

2026-12-01. Created by lead-1130 at Frans's word, to continue 028-todo
from 028-98.

2026-12-01. 036-01 registered: six of the lead skill's watchdog tests
fail.

2026-12-07. 036-02 registered from 035-10, section 12, and investigated:
a failed read writes the write buffer at once (not with `FileStream`'s
own I/O errors); options for Frans, A recommended.

2026-12-07. 036-01 closed: a test bug, the test's limit file had a
fixed week; the watchdog was right.

2026-12-08. 036-03 registered: `java/build.sh` needs `unzip` and does
not say so; found on a Linux server without it.
