028-94. Implement: the Pub API's Javadoc, consolidated and shorter
==================================================================

Status: done (2026-11-30): both passes and the reviews' fixes landed
on `main` (Frans, 2026-11-30). Kind: Implement. Frans: the three
wordings changed to what the code supports (F-D-1, F-B-1, F-C-1) and
the text that could move to an item stay his to look at.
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

Frans: to read the branch and decide whether it lands, the first pass
alone (up to `472c9fef`) or both; and to confirm the three wordings that
the first pass changed to what the code supports (F-D-1, F-B-1, F-C-1,
under "Found").

Done when: each statement of the contract stated in full once, at its
home, and elsewhere in a clause with a link; each method's comment
starting with a sentence of what the method does; no statement lost,
weakened, strengthened or changed in meaning (`inventory.md` gives each
one's home); comments only, shown by comparing the sources with their
comments stripped; `java/javadoc-pub.sh` prints `JAVADOC PUB OK` and
`java/before-commit.sh` prints `BEFORE COMMIT OK`.

First step: an inventory of every statement an application may rely on
or must obey, with every place that states it.


Result: the first pass
----------------------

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
  paragraph, which restated "Errors" statement by statement but for one
  sentence, on a refusal before a transaction's checks, whose twin is
  `DbException`'s "A refusal": the review put that sentence back, with a
  link to `DbException`).

### Where the durability text lives

The storage model is under review (035-03, 035-10), and this text will
be rewritten after its decisions. After both passes it is in:

* The guide (`bergdb.pub`'s package.html): "Errors", "Durability: what a
  crash keeps" (with the paragraph on a power loss and "The write buffer
  and the buffer time"), "The files and the directory" (with "The
  directory", "A backup of a running database" and the full disk).
* `Database`'s class comment: "Stop or close each Database".
* `Database`: `stop()` (its first paragraph), `close()`, `sync()`,
  `sync(SyncLevel)`, the crash sentences of `setRetainDuration()`,
  `setStartupDistanceInMb()` and `deleteIndex()`,
  `getFirstAvailableLookupTime()` (a restart after a crash).
* `Connection.sync()` and `sync(SyncLevel)`, `Transaction.sync()`,
  `SyncLevel`, `Job.join()`, `IndexBuilder.start()`.
* `DatabaseBuilder.create()` and `start()` (created.txt, what a start
  writes and refuses), `DatabaseMissingException`,
  `DatabaseNotCreatedException`.
* `DbFailedException` links to the guide's "Errors" for what the next
  start recovers.

After the first pass alone, the first three of the guide's sections were
sections of `Database`'s class comment.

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
  `Connection.rw()` says that such a read throws it. Not added in the
  first pass; added in the second.
* F-A-2. `DbByteArray`'s constructor has no `@throws`, though it throws
  `IllegalArgumentException` for null and for a value that is too long.
  Not added in the first pass; added in the second.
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
  `git log --oneline main..028-94-javadoc-pub`. The first pass alone is
  `main..472c9fef`; the second pass `472c9fef..028-94-javadoc-pub`
  ("Second pass" below).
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


Second pass
-----------

A second pass was made on 2026-11-30 on top of the first, in commits of
its own, so that the first pass can land alone or with it. Its aim is the
reader's: a programmer reads the guide (`bergdb.pub`'s package.html)
once from top to bottom, a type's class comment when starting to use the
type, and a method's comment when calling it; each paragraph was judged
by whether a programmer needs it to use the Pub API correctly. The
rules of the first pass hold: comments only, no statement lost,
weakened, strengthened or changed; Frans's decided texts and the
durability text moved at most.

The commits:

* First pass: `91d3745f`, `1929044f`, `551343f5`, `f852764f`, and the
  entry `472c9fef`.
* Second pass: `c485362b` (the guide takes the rules that span types),
  `1fe901af` (Database's methods in fewer words; "Keys" to the guide),
  `e8f422f9` (Limits and `start()` in fewer words; the two `@throws`
  added; Job's clause restored), `9a95e8e1` (UsePrimaryBuilder),
  `ea4a8cb9` (the guide's "Good to know"), `27fa8ea7` (Database's first
  sentence), and the entry's update after them.

The figures of the three states (Javadoc lines; package.html in lines):

| | 214ee9bf | 472c9fef | Second pass |
|---|--:|--:|--:|
| Javadoc, 43 files                 | 3,507 | 3,281 | 3,076 |
| Database.java                     |   700 |   652 |   483 |
| Database's class comment          |   155 |   193 |    42 |
| Connection.java                   |   560 |   514 |   472 |
| Connection's class comment        |    74 |    69 |    22 |
| package.html                      |   480 |   477 |   698 |
| The Javadoc and package.html      | 3,987 | 3,758 | 3,774 |

So the second pass moved about 230 lines into the guide and cut about
the same number elsewhere: the text as a whole is as long as after the
first pass, but each concept is now stated once, where a reader looks
for it, and a type's class comment says what the type is. What keeps it
long is listed below: Frans's decided texts and the durability text,
which the rules keep, the measured figures, and internals that no item
of 027 describes yet.

### The guide and the class comments: the homes chosen

* The guide is the home of what spans types, read once: the examples,
  "Good to know" (a digest whose bullets link to the rules), and the
  rules in full: "Keys" (new: the key's form and what a key costs, from
  `Connection`), "Limits", "Threads" (new, from `Connection`), "Errors",
  "Durability: what a crash keeps" (with the write buffer and the buffer
  time), "The files and the directory" (with a backup of a running
  database and a full disk) and "Interrupts" (new, all four from
  `Database`'s class comment), then "The API and its jar", "Strings",
  "Objects", "Null and absent fields" and "Encryption". A key, a thread,
  an error, a crash, the files and an interrupt concern every type that
  takes a key, a connection, a builder, an action's environment, an
  iterator, every call that can fail or wait; `Database`'s class comment
  was 155 lines (193 after the first pass) of such rules, read by whoever
  starts with `Database` and missed by whoever starts elsewhere.
* A class comment is the home of what the type is, its example and its
  own rules: `Database` (stop or close it, what a started database
  holds, its settings: 42 lines), `Connection` (what it does, one
  thread, links to the rules: 22 lines), `DatabaseBuilder`, `WBuilder`,
  `RwEnvironment` (its threads, refused calls), `IndexBuilder` (the index
  function), `UsePrimaryBuilder`, `UseIndexBuilder`, `DbObject` (the
  stored format's model), `Limits` (the constants and the checks).
* Time and lookups, transactions, indexes and maintenance stay with their
  methods and types: their rules are the contract of a method or a type
  (`setLookupTime()`, `freezeLookupTime()`,
  `getFirstAvailableLookupTime()`, `setRetainDuration()`; `rw()`,
  `WBuilder`, `put()`'s refusals; `IndexBuilder`, `UseIndexBuilder`;
  `maintain(int budget)`), which a programmer reads when calling it; the
  guide's examples ("Earlier states", "Read, then write", "Indexes") and
  "Where to read more" lead there. Moving them into the guide would put a
  method's contract away from the method.

### What changed besides

* Database's methods in fewer words: `setRetainDuration()` 61 lines to
  54, `setStartupDistanceInMb()` 61 to 56, `maintain(int budget)` 86 to
  79 (57, 58 and 86 after the review, which restored conditions and
  hedges), `getStreamSize()`, `setCacheSizeInMb()`,
  `getFirstAvailableLookupTime()`. How reclaim and `maintain()` work
  inside is cited from 027-13 (sections 1, 1.2, 1.7 and 1.10, read for
  this), with the consequence for the application kept; `inventory.md`,
  "The second pass", names each sentence left to 027-13.
* In `maintain(int budget)` 028-75's paragraph (what a later write
  costs, that a call does not tell how much it gave back), Frans's words
  of 2026-11-10, the R7 sentence and the `@throws` stand word for word.
* `Limits` leaves the count of an index entry's levels to the guide's
  "Limits"; `DatabaseBuilder.start()` says the refusal of an earlier
  release's database in one sentence; `UsePrimaryBuilder` leaves the
  freeze and the stop to `Connection` and `Database`; the guide's "Good
  to know" keeps its advice and links to the sections.
* F-C-3 and F-A-2 closed: `RwEnvironment.get()` declares
  `LookupTimeNotAvailableException`, in the words of `Connection.rw()`
  and the exception; `DbByteArray`'s constructor declares
  `IllegalArgumentException` for null and a value over a stored value's
  limit, as `ObjectFormat.checkValueSize()` throws.
* The three wordings that the first pass changed to what the code
  supports stay, for Frans to confirm: F-D-1 (`freezeLookupTime()`, "may
  throw"), F-B-1 (created.txt written once the creation is durable),
  F-C-1 (when an index build fails).

### The line-by-line reading of groups A to C

Every changed line of the first pass's commits `1929044f`, `551343f5`
and `f852764f`, which subagents had written, was read against
`inventory.md`. One clause had been dropped: `Job`'s class comment said
that `getStatus()` "follows a build without exceptions" (C-62); it is
restored. No other statement was lost, weakened, strengthened or
changed; each moved statement was found at its home: DbObject's (the
constructor's refusal of format 1, `Builder.build()`'s limits, each
Builder's thread rule, `DbValue`'s sealed package and U5-10), DbArray's
element types (DbObject's model), DataFormatException's places,
`DatabaseBuilder.start()`'s exceptions (DatabaseMissingException's three
cases with what the start did not write, DatabaseNotCreatedException's
way out), Limits' sentences in the guide's "Limits", `Action.run()`'s
first paragraph (the same meaning in other words), RwEnvironment's (the
environment's validity, a get's classes), IndexBuilder's and Job's
(IndexBuildException), UsePrimaryBuilder's (`Connection.get()`). The
second pass was written and read line by line by one agent.

### Text that could move to an item

Text on how BergDB works inside that no item of 027 describes yet; kept,
for Frans to decide:

* `Database.setStartupDistanceInMb()`: how the startup section follows
  the setting, commit by commit (6 lines; 007-06, 007-07): to 027-11.
* `Database.setCacheSizeInMb()` and `DatabaseBuilder.cacheSizeInMb()`:
  how eviction works, batches of 2 ms, down to three quarters of the
  budget, least recently used, a read's wait (about 12 lines): to 027-12,
  a stub now.
* The guide's "Keys": key nodes of 7 bytes and shared starts (5 lines)
  and the measured costs (11 lines; 020-24-13, 024-08): to 027-07, a stub
  now.
* `Database`'s "What a started database holds": how the write buffer
  grows and shrinks (6 lines; 026-07): to 027-14.
* The guide's durability text: the write buffer's mechanics (6 lines),
  the power-loss paragraph's zeros, IDs and checks (24 lines), "The
  files" (files before a gap, created.txt's ID; 20 lines): to 027-14 and
  027-11 when 035's decisions rewrite it; kept word for word until then.
* `DbObject`'s "The lookups": the binary search on the table of fields
  (1 line): to 027-18, a stub now.
* `DatabaseBuilder.start()`: the magic bytes of the last meta block, one
  every 200,000 bytes (3 lines): 027-03 has the format.
* The measured figures at their homes (`setRetainDuration()` 8 lines,
  `setStartupDistanceInMb()` 14, the guide's "Keys" 11,
  `DatabaseBuilder.cacheSizeInMb()` 3): their items hold them; kept, as a
  reader sizes a database by them; they could be cited instead.

### Comments that stay over about 40 lines, and why (after the review)

* `DatabaseBuilder.start()`, 106: what a start recovers and refuses, and
  each exception with what the start has written (recovery text).
* `Time.resolve()`, 86: the grammar of a time string, which a caller
  needs to write one.
* `Database.maintain(int budget)`, 86: 028-75's decision, Frans's words,
  the R7 sentence, the budget and how long a call takes, each a part of
  the call's contract; its mechanics are cited from 027-13.
* `Connection.get()`, 74: the home of what a read gives for each class,
  which the other reads link to; the database's own byte[]; how an object
  of format 1 is told; six exceptions.
* `Connection.rw()`, 65: the R7 and UA-3 text (kept), conflicts, calls
  inside the action, five exceptions.
* `Database.setStartupDistanceInMb()`, 58, and `setRetainDuration()`,
  57: the settings' homes, with the measured figures.
* `Connection.put()`, 55: the home of a transaction's refusals and its
  size count, to which `delete()`, `rw()` and `WBuilder.execute()` link.
* `Connection.transactionInfo()`, 50: what it describes, reclaim's
  copies, the walk of a key's versions, four exceptions.
* `Database.stop()`, 42: what a stop refuses and what it writes
  (durability text).
* Class comments: `DbObject`, 71 (the stored format's model, its bytes,
  lookups, copies); `IndexBuilder`, 56 (the index function);
  `UsePrimaryBuilder`, 52 (what a listing lists and when it throws);
  `Limits`, 47 (the constants, the check of a key, an example);
  `UseIndexBuilder`, 45 (the order and the bounds of a scan).


Review
------

2026-11-30: two independent reviews, one for each pass (`214ee9bf` to
`472c9fef`, and `472c9fef` to `d7d8bcfa`), read-only, every hunk. No
statement was lost outright; each review compiled both trees with `javac
-g:none` and found the class files identical. The findings, each fixed
in `9314abeb` (comments only):

* S2. The guide's "The directory" had lost "In this process" and turned
  the instruction "start another database on the same directory only
  after this one is closed" into a promise (the lock of a recreated path
  is the JVM's, FileStream's `LOCKED_DIRS`): both restored; inventory D-1
  corrected.
* S2. `Connection.setLookupTime()`: a started read "can" be refused (it
  is refused only if it reaches bytes below the cut,
  `Db.expiredIfReadBelowCut`): restored.
* S2. `setRetainDuration()`: the cut's third condition, the startup
  section moved past the iteration's end (027-13, sections 1.5 and 1.6),
  restored.
* S2. `setRetainDuration()`: where the stream kept begins, the last cut
  point, where the iteration before the cut one began: restored, with
  027-13, section 1.3 (read); the inventory's citation corrected.
* S3. `useIndex()` points to `freezeLookupTime()`, the home, not get().
* S3. `getFirstAvailableLookupTime()`: "While such a job runs" restored.
* S3. `maintain()`, the budget: "an indication", "depending on its
  state", "Most parts are small", "the last of them whatever its size",
  "can write a whole value of 8 MiB beyond it" restored.
* S3. `maintain()`, the floor of about 200 kB: only "after a pass that
  ends so" (027-13, section 1.10, M5), as before; "How long a call takes"
  as before too ("and goes on when none does", "What a caller can rely
  on").
* S3. `setStartupDistanceInMb()`: the instruction "call it right after
  start()" and "DatabaseBuilder has no method for it" restored.
* S3. `setRetainDuration()`: "The cost is lower for a long duration."
* S3. `getStreamSize()`: "The storage may hold a little more: a file
  storage drops whole files", as after the first pass.
* S3. The guide's "Keys": "A key's suffix decides whether an object may
  be put at it" ("Objects": a String or a byte[] may be put at any key).
  "Keys" was reordered and merged from `Connection`'s paragraphs, not
  moved word for word; its limit of 111 bytes and keyBytes()/checkKey()
  are now a clause and a link to "Limits", their home.
* S3. `Limits.MAX_LEVEL_BYTES` points to the guide's "Limits".
* S3. The guide as one text: "The files" links to "Errors" for "the
  checks"; one heading for "What a crash keeps" (the bold lead-in gone,
  its citation inside the first sentence).
* S3. `RwEnvironment.get()`'s added tag in `Connection.rw()`'s words
  (the read time, whatever the key); `DbByteArray`'s tag names the limit
  it checks, `ObjectFormat.checkValueSize(5 + length)` against the
  format's largest value, 2^31 - 1 less 12 (R15), not L4.
* S3. The entry's accuracy: `RwEnvironment`'s class comment (a sentence
  of "Threads" merged with the first paragraph's) and `Action.run()`'s
  first paragraph (reworded) are as at `214ee9bf` again, but the link to
  the guide's "Errors". `DbFailedException`'s removed sentence on a
  refusal before a transaction's checks has its twin in `DbException`'s
  "A refusal", not in "Errors": the sentence is back, with a link to
  `DbException`, and "Where the durability text lives" no longer says
  that the paragraph restated "Errors" whole.
* S3. Comments outside `bergdb.pub` that cited `Database`'s "Errors" or
  "Interrupts": `PubTesterJavadoc` (five) and `ReclaimMaintainTester`
  (one) now cite the guide; `Db.java` is left (below).
* S3. Lines that the passes had split without reflowing are reflowed,
  their text unchanged (checked by comparing the comments' words).

A look of the same agent through both passes' diffs for the same kinds of
slip (each sentence of `214ee9bf` with "can", "may", "about", "while",
"until", "only", "if", "when" and the like that no longer stands word
for word, read against its new wording) found three more, fixed in the
same commit: "Stop or close each Database" had lost "once it is no
longer used" (from `stop()`); `setStartupDistanceInMb()` "may use 200 to
1000" had become a plain value; `maintain()`'s "goes on when none does"
and "What a caller can rely on" (restored with the paragraph).

What the reviews checked and found right: F-D-1, F-B-1 and F-C-1 against
the code; the sections moved to the guide, word for word apart from
links and "Keys"; the two added `@throws`, true in the code; the
citations of 027-13; the class files identical.

A verification of the fix commit `9314abeb` on 2026-11-30, read-only,
the class files identical, confirmed the fixes and found three things
left: `FileStream`'s citation of `Database`'s "What a crash keeps" (and,
by the grep it asked for, the same kind in `KillRestartHarness`, the
apps KeyLimits, E6Refusals, KillBytes, FileHandling and LiveCopy and in
`apps.sh`'s list of the apps); a line of 128 characters in
`Limits.MAX_LEVEL_BYTES`; lines split and not reflowed in
`PubTesterJavadoc` and `ReclaimMaintainTester`. Fixed in `301874a6`,
comments only.

After the fixes: Javadoc lines 3,089 (43 files), `Database.java` 492
(its class comment 41), `Connection.java` 473 (22), package.html 689
lines.

At landing
----------

* `java/src/bergdb/core/Db.java`, line 1119, cites "(Database,
  "Interrupts"; bergdb 005-46)", a section that is now the guide's
  "Interrupts". Not changed here, as branch 028-95 changes `Db.java`:
  change it to the guide when both have landed.
* `items/027-algorithms/14-storage.md`, line 106: "the Pub API's
  `Database` gives the procedure in its words ("A backup of a running
  database")", now a paragraph of the guide's "The files and the
  directory".
* `items/027-algorithms/01-docs-2026-11-12/levels.md`, line 811:
  "`Database`'s Javadoc, "The files", says so", now the guide's; 027-01
  is a snapshot that is not updated.


Log
---

2026-11-30. Registered by lead-1130 from Frans's remark of 2026-11-30
and built by an agent of lead-1130 on the branch `028-94-javadoc-pub`
(from `214ee9bf`), three of its subagents taking the groups A to C of
`inventory.md`. Gates: JAVADOC PUB OK; BEFORE COMMIT OK; the stripped
sources identical.

2026-11-30. Second pass by the same agent of lead-1130, on top of the
first, in commits of its own: the guide takes the rules that span types
(Keys, Threads, Errors, Durability, The files and the directory,
Interrupts), Database's and Connection's class comments say what the
type is, Database's methods in fewer words with 027-13 cited for how
reclaim and maintain() work; F-C-3 and F-A-2 closed; the line-by-line
reading of groups A to C restored one clause (C-62). Gates: JAVADOC PUB
OK; BEFORE COMMIT OK; the stripped sources identical to `214ee9bf`'s.

2026-11-30. Two independent reviews of both passes, read-only; their
findings (four S2, the rest S3) and three more of the same kind fixed in
`9314abeb`, comments only; "Review" and "At landing" above. Gates:
JAVADOC PUB OK; BEFORE COMMIT OK; the stripped sources, with
`PubTesterJavadoc` and `ReclaimMaintainTester`, identical to
`214ee9bf`'s.

2026-11-30. Landed on `main` by lead-1130 at Frans's word, both passes
with the reviews' fixes, together with 028-95. The first two points of
"At landing" done with it: `Db.java`'s citation of "Interrupts" and
027-14's of the backup's procedure now name the guide; 027-01's
`levels.md` stays, a snapshot. Gates on the combined tree: JAVADOC PUB
OK; BEFORE COMMIT OK. Done.
