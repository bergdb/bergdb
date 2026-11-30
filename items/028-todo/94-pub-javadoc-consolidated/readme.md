028-94. Implement: the Pub API's Javadoc, consolidated and shorter
==================================================================

Status: built on the branch `028-94-javadoc-pub`, not landed; for Frans
to read. Kind: Implement. Frans: to read the branch and decide whether
it lands.
Created 2026-11-30 by Frans Lundberg.

What: the Javadoc of the Pub API, the packages `bergdb.pub` and
`bergdb.pub.util` (43 Java files, 3,507 Javadoc lines in 5,960 on
`214ee9bf`), with `java/src/overview-pub.html` and the two
`package.html` files. `Database.java` had 700 Javadoc lines of 750,
`Connection.java` 560 of 641.

Why: Frans finds the Javadoc sometimes too long and not consolidated
(2026-11-30). It grew by many separate decisions and fixes, each adding
paragraphs where it applied: the same fact stated in several places, in
different words, and a method's comment that runs long before it says
what the method does.

Frans: to read the branch and decide whether it lands.

Done when: each statement of the contract stated in full once, at its
home, and elsewhere in a clause with a link; each method's comment
starting with a sentence of what the method does; no statement lost,
weakened, strengthened or changed in meaning (`inventory.md` gives each
one's home); comments only, shown by comparing the sources with their
comments stripped; `java/javadoc-pub.sh` prints `JAVADOC PUB OK` and
`java/before-commit.sh` prints `BEFORE COMMIT OK`.

First step: an inventory of every statement an application may rely on
or must obey, with every place that states it.


Result
------

All 43 Java files and the three HTML files were read and inventoried; 25
Java files and `package.html` changed, the others left as they were
(below). Comments only: the sources with every comment stripped are
identical before and after.

Javadoc lines (lines inside `/** ... */`), before (`214ee9bf`) and
after:

| File | Before | After |
|---|--:|--:|
| Database.java        |   700 |   652 |
| Connection.java      |   560 |   514 |
| DbObject.java        |   387 |   367 |
| DatabaseBuilder.java |   209 |   192 |
| Time.java            |   195 |   190 |
| WBuilder.java        |   131 |   110 |
| RwEnvironment.java   |   118 |   104 |
| DbArray.java         |    78 |    64 |
| The other 35 files   | 1,129 | 1,088 |
| Total, 43 files      | 3,507 | 3,281 |

`package.html` went from 480 lines to 477; the overview and
`util/package.html` are unchanged.

The longest comments, before and after (lines):

* `Database` (the class): 155, 193. It took the sections that were
  repeated in `stop()` and `setStartupDistanceInMb()` (below).
* `Database.stop()`: 86, 42.
* `Database.setRetainDuration()`: 79, 61.
* `Database.setStartupDistanceInMb()`: 73, 61.
* `Database.maintain(int budget)`: 86, 86 (kept word for word).
* `Database.getFirstAvailableLookupTime()`: 39, 30.
* `DatabaseBuilder.start()`: 110, 107.
* `Time.resolve()`: 87, 86 (the time format's definition).
* `Connection.get()`: 75, 73.
* `Connection.rw()`: 66, 65 (the R7 text kept word for word).
* `Connection.setLookupTime()`: 38, 25; `Connection.currentTime()`: 17,
  4.
* `DbObject` (the class): 88, 71.

The reduction is small, 6 percent, because most of the length is
statements that occur once, and because the rules of the task keep much
of the text word for word: about half of `Database`'s Javadoc, by
characters, is its durability, crash and recovery text and
`maintain(int budget)`. Measured figures stay at their homes, as a reader
sizes a database by them.

### The principles applied

* Each statement has one home, where it is stated in full:
  * `Database`'s class comment for what concerns the whole database, in
    sections: "Errors", "The files", "The directory" (new, from
    `stop()`), "A backup of a running database", "What a crash keeps",
    the full disk, "Interrupts", "Stop or close each Database", "What a
    started database holds" (new, from the class comment, `stop()` and
    `setStartupDistanceInMb()`), "The write buffer and the buffer time"
    (moved from `stop()`), "Settings" (new: a setting that changes the
    stream's bytes is kept in the stream, before said in three
    setters).
  * `Connection`'s class comment for "Threads" and "Keys"; the package
    page for "Limits", "Strings", "Objects", "Null and absent fields",
    "Encryption"; `DbObject` ("The model") for the stored format.
  * A method's comment for what concerns that method only; a statement
    used by several methods at the first of them that needs it (the
    size of a transaction at `Connection.put()`, the classes of a get at
    `Connection.get()`, what a stop refuses at `Database.stop()`).
* Elsewhere a clause at most, with `{@link}` or the plain reference that
  the text already used (`Database`, "Errors"). An item citation stays
  at the home and goes from the places that now only link.
* A method's comment starts with one sentence of what it does, then
  what is particular to it, then the parameters, the return value and
  each exception with when.
* Every `@throws` that existed stays: the type and when it is thrown;
  its text cut to the condition and a link where the home says the
  rest (six `@throws DbFailedException` of `Connection` and `WBuilder`
  repeated "it then refuses every transaction and read until it is
  restarted"; now a link to "Errors").
* The terms of the existing text, unchanged; no new term.
* History removed where a reader of this release does not need it:
  the write buffer of 10 MB until release 2026.6 (U10-2, 026-07); "since
  release 2026.6" of the startup distance's builder method (028-13);
  `WBuilder`'s behaviour until release 2026.5 and rule 3's old limit of
  `IndexBuilder`; `Clock`'s margin until 031-06; the account of the fault
  in `DbObject.getBytes()` and `DbByteArray.getByteArray()` (its item
  citation kept). Each is in its item and the release notes.
* Kept word for word, moved at most: Frans's decided texts of
  2026-11-29 and 2026-11-30, the Javadoc of `maintain(int budget)`
  (028-75, with 028-83, 028-84 and 028-90 in it), of `rw()`,
  `Action.run()` and `RwEnvironment` on what an action's code may do
  (UA-3, 010-R7), and `Database`'s "Errors"; and every text on
  durability, `sync()`, forcing, what a crash keeps and recovery, where
  only repetition was removed (two cases: `stop()`'s "A program that ends
  without stop() or close() loses what is still in the buffer", which
  "Stop or close each Database" says; `DbFailedException`'s second
  paragraph, which restated "Errors" statement by statement).

### Where the durability text lives

The storage model is under review (035-03, 035-10), and this text will
be rewritten after its decisions. After this change it is in:

* `Database`'s class comment: "Errors", "The files", "The directory",
  "A backup of a running database", "What a crash keeps" with the
  paragraph on a power loss, the full disk, "Stop or close each
  Database", "The write buffer and the buffer time".
* `Database`: `stop()` (its first paragraph), `close()`, `sync()`,
  `sync(SyncLevel)`, the crash sentences of `setRetainDuration()`,
  `setStartupDistanceInMb()` and `deleteIndex()`,
  `getFirstAvailableLookupTime()` (a restart after a crash).
* `Connection.sync()` and `sync(SyncLevel)`, `Transaction.sync()`,
  `SyncLevel`, `Job.join()`, `IndexBuilder.start()`.
* `DatabaseBuilder.create()` and `start()` (created.txt, what a start
  writes and refuses), `DatabaseMissingException`,
  `DatabaseNotCreatedException`.
* `DbFailedException` now links to "Errors" for what the next start
  recovers.

### Found

Stale, contradictory or wrong statements, with the evidence; the IDs are
`inventory.md`'s.

* F-D-1. `Connection.freezeLookupTime()` said that after the retain
  duration "reads at the frozen time throw
  LookupTimeNotAvailableException". `Database.getFirstAvailableLookupTime()`
  says that the time moves only when reclaim decides a cut, and that
  older states stay readable meanwhile; in the code `Reclaim` sets it
  only in `applyCut()` and at a start (`initFromDb()`). Changed to "may
  throw", the statement that the code supports.
* F-B-1. `DatabaseMissingException` said that a creation writes
  created.txt "once its first bytes are durable"; `DatabaseBuilder.create()`,
  `DatabaseNotCreatedException` and the exception's own second case say
  "once the creation is durable". `Db.start()` syncs the creation's two
  records (`syncCreation()`, 028-18) and then calls `writeCreatedTxt()`.
  Changed to the latter.
* F-C-1. Two wordings of when an index build fails: `IndexBuildException`
  said "any other RuntimeException, a bug in BergDB", `JobStatus.FAILED`
  "an exception that is neither a stop of the database nor a refusal".
  `IndexBuilderImp` ends the build's thread on a stop and retries on a
  `DbException` or `LookupTimeNotAvailableException`, so the second holds;
  `IndexBuildException`, the home, now carries `JobStatus`'s words.
  That an expired read is retried is in no Javadoc; not added.
* F-B-2. `package.html` says "memory() gives a database in memory, gone
  when it closes"; `DatabaseBuilder.start()` says that once that
  database has closed, the same builder starts a database on its closed
  stream that reads the data (`DatabaseBuilderImp.refuseStreamInUse()`).
  True of a new `memory()`; not changed.
* F-B-3. `DatabaseBuilder.cacheSizeInMb()`: "evicts those used least
  recently"; `Eviction.sweep()` is CLOCK, an approximation of that
  order. Not changed.
* F-C-2. `IllegalDbStateException` says that it is thrown "before it has
  been started": only the Core's `Db` does (`Db.assertStateIsZero()`); no
  Pub API call reaches a database before its start. Not changed.
* F-C-3. `RwEnvironment.get()` declares no `LookupTimeNotAvailableException`,
  though `ReadInterface.get()`, which it overrides, does, and
  `Connection.rw()` says that such a read throws it. Not added.
* F-A-2. `DbByteArray`'s constructor has no `@throws`, though it throws
  `IllegalArgumentException` for null and for a value that is too long.
  Not added.
* F-A-1, no contradiction: `DbObject` said "No class outside BergDB
  extends DbValue", `DbValue` "outside this package"; both hold (a
  package-private constructor, a sealed package). `DbValue`'s wording is
  the home.

### Left alone, and why

* `Database.maintain(int budget)`, the "Errors" text, the R7 text of
  `rw()`, `Action.run()` and `RwEnvironment`: Frans's decided wording.
* The durability, crash and recovery text (above), but for repetition.
* `UseIndexBuilder`, `Transaction`, `TransactionInfo`, `Kv`,
  `NoSuchIndexException`, `IndexAlreadyExistsException`,
  `IllegalDbStateException`, `DbException`, `Duration`, `TestClock`,
  `Factory`, `StartupInfo`, `SyncLevel`, `DatabaseNotCreatedException`,
  `BadFormatException`, `LookupTimeNotAvailableException`, `DbLong`,
  `DbDouble`, `DbBoolean`: short, each statement stated once (the
  inventory says so for each). `DbException` was shortened once and
  restored, as the shorter text stated more than the original.
* `Time.resolve()`'s format definition and `Time`'s private test
  methods (about 60 of its 190 lines, not rendered).
* `package.html` but for three passages: its examples, its rules (the
  homes of "Limits", "Strings", "Objects", "Null and absent fields") and
  "Good to know", a digest for a new user whose bullets are clauses
  with links. Changed: "Objects" lists the seven types and links to
  `DbObject` ("The model") for the rest, which it restated (a NaN's
  payload, said only there, moved into `DbObject`'s table); the write
  buffer's bullet and the index build's bullet are now clauses with
  links.
* The overview and `util/package.html`: short, each statement once.
* Code comments, such as `Connection.java`'s trailing log of 2012 to
  2014: not Javadoc.

### How to read the change

* The commits, one group of types each, then this entry:
  `git log --oneline main..028-94-javadoc-pub`.
* The diff, best read by words:
  `git diff --word-diff main...028-94-javadoc-pub -- java/src`; or one
  commit at a time with `git show --word-diff <commit>`.
* The rendered pages: `java/javadoc-pub.sh`, then
  `java/build/javadoc-pub/index.html`.
* `inventory.md` beside this file: every statement (356), the places
  that stated it before, and its home after; 124 of them are marked
  "dup", stated in more than one place before.
* The comments-only check was made with a script outside the
  repository: every comment (`//`, `/* */`, `/** */`) stripped from the
  43 Java files, string literals respected, lines left blank by a
  comment dropped, other lines kept with their whitespace; the output
  of `214ee9bf` and of the branch is identical, 2,200 lines. `git diff
  --stat` and `git diff -w --stat` name the same files.


Log
---

2026-11-30. Registered by lead-1130 from Frans's remark of 2026-11-30
and built by an agent of lead-1130 on the branch `028-94-javadoc-pub`
(from `214ee9bf`), three of its subagents taking the groups A to C of
`inventory.md`. Gates: JAVADOC PUB OK; BEFORE COMMIT OK; the stripped
sources identical.
