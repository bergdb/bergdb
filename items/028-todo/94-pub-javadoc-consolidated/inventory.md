# 028-94. The inventory of the Pub API's Javadoc

Every statement of the Pub API's Javadoc on `214ee9bf` that an application
may rely on or must obey: a promise, a limit, a rule for the caller, an
exception and when, a default, a unit, thread-safety, durability,
ordering, a warning. Each bullet gives its ID, the statement in short,
"Before:" the places that stated it, "Home:" where it is stated in full
after the change, and "Elsewhere:" the places that now say it in a clause
with a link. "dup" marks a statement that was stated in more than one
place before. A type's name stands for its class comment, a method for
its comment; "the package" is `bergdb.pub`'s package.html. Item
citations are written without "bergdb".

The bullets below give each statement's home after the first pass. The
second pass (the section that follows) moved some homes and cut some
places to a clause; where it names a statement, its home is the one it
gives.

## The second pass: homes that changed

The guide is `bergdb.pub`'s package.html; "the guide's X" is its section
X under "The rules in full".

* D-2, D-3, D-4 (errors, a failed database, what fails only the call):
  home now the guide's "Errors", moved word for word; the item citation
  019-10 set inside the first sentence, "see getFirstAvailableLookupTime()"
  a link to Database's. Elsewhere every "Database, "Errors"" is now a link
  to the guide's.
* D-8, D-9 (what a crash keeps, a power loss) and D-16 (the write buffer
  and the buffer time): home now the guide's "Durability: what a crash
  keeps", word for word. Database's "Stop or close each Database" (D-12)
  links to it for the buffer time.
* D-5 (the files), D-6 (the directory), D-7 (a backup of a running
  database), D-10 (a full disk): home now the guide's "The files and the
  directory", word for word but "this one" of D-1's clause, now "it", and
  links in place of "above". D-1's home stays DatabaseBuilder.start().
* D-11 (interrupts): home now the guide's "Interrupts", word for word,
  the citation 005-46 inside the first sentence.
* D-12, D-13, D-14, D-15, D-17: Database's class comment, as before; it
  now opens with what the type is and the list of the guide's sections.
* N-2, N-3 (threads; each thread its own connection): home now the
  guide's "Threads", word for word. Connection's class comment keeps a
  clause and a link; the guide's "Good to know" keeps its advice and a
  link.
* N-4, N-5, N-6 (the key format; the limit of 111 bytes as stored, home
  still the guide's "Limits"; what a key costs): home now the guide's
  "Keys", the measured figures in a paragraph of their own, in fewer
  words. Limits' reference to Connection's "Keys" now links to the
  guide's.
* N-7, N-8 (strings, objects): Connection's class comment now one
  sentence with links to the guide's Keys, Limits, Strings, Objects and
  Null and absent fields; their homes unchanged.
* D-41, D-42, D-43 (reclaim's cost, its iterations, what stays on disk):
  setRetainDuration(), in fewer words. Left to bergdb 027-13 (sections 1
  and 1.2), cited: that the commits of an iteration rewrite a part each,
  at most a quarter of the stream's growth. After the review: the cut's
  three conditions are stated, the third, the startup section moved past
  the iteration's end, with 027-13, sections 1.5 and 1.6; where the stream
  kept begins (the last cut point, where the iteration before the cut one
  began) is stated, with 027-13, section 1.3.
* D-48 (the startup section follows the setting) and D-55 (eviction's
  batches after a decrease): in fewer words, every statement kept (no
  item of 027 says them; the readme lists them under "Text that could
  move to an item").
* D-62 (maintain(int budget)): 028-75's paragraph, Frans's words of
  2026-11-10, the R7 sentence and the @throws stand word for word. The
  rest: left to bergdb 027-13, section 1.10, cited: that a part's cost is
  what its record writes and a quarter of what its step reads and that
  data deleted before the pass is not read again (the consequence kept: a
  pass costs about the live data). After the review the paragraphs on the
  meta block (the floor of about 200 kB after a pass that ends so), the
  budget (an indication, used less depending on the state, most parts
  small, the last value whole, up to 8 MiB beyond it) and how long a call
  takes stand as before the second pass, with 027-13, section 1.10,
  cited.
* D-63 (getStreamSize()): as after the first pass (the storage may hold
  a little more, a file storage drops whole files, when a decided cut's
  files go), with 027-13, section 1.7, cited; the second pass's shorter
  text was undone by the review.
* B-38, B-39 (a database of an earlier release refused):
  DatabaseBuilder.start(), the two cases in one sentence, every
  statement kept.
* B-71 (how an index entry's levels are counted, L6): home the guide's
  "Limits" alone; Limits' class comment a clause and a link. That one
  string level holds 110 ASCII characters, said only by Limits, moved into
  the guide's "Limits".
* C-62: Job's class comment says again that getStatus() "follows a build
  without exceptions", which the first pass had dropped as said by
  getStatus() (found by the line-by-line reading of groups A to C).
* C-72, C-73 (a listing's lookup time; an iterator after a stop):
  UsePrimaryBuilder now says them in clauses, with the homes
  Connection.freezeLookupTime() and Database.stop().
* P-2 ("Good to know"): the bullets on keys, threads, a failed database,
  an index build and the write buffer keep their advice in a clause and
  link to the guide's sections, IndexBuildException and Database.
* F-C-3: RwEnvironment.get() now declares LookupTimeNotAvailableException
  (home of the rule: Connection.rw()). F-A-2: DbByteArray's constructor
  now declares IllegalArgumentException for null and a value over a
  stored value's limit (A-58).

## The review fixes: homes after them

Two reviews of both passes (2026-11-30) found the slips that the readme
lists under "Review"; the fixes (commit `9314abeb`) give these homes and
wordings:

* D-1: the guide's "The directory" says "In this process" again and
  gives the instruction to start another database only after the first is
  closed; DatabaseBuilder.start() stays the home of the refusal.
* N-18: Connection.setLookupTime() says "can happen" again; the home of
  when is Database.getFirstAvailableLookupTime().
* N-21: Connection.useIndex() points to freezeLookupTime(), the home.
* N-4, N-5: the guide's "Keys" states the key's form; the limit of 111
  bytes, how it is counted and Limits.keyBytes() and checkKey() are the
  guide's "Limits" alone, "Keys" a clause and a link. "Keys" was reordered
  and merged from Connection's paragraphs, not moved word for word.
* D-8: the guide's durability section has one heading; the citation
  020-24-13, U13-3 is inside its first sentence.
* D-5: "The files" links to "Errors" for "the checks".
* B-71: Limits.MAX_LEVEL_BYTES points to the guide's "Limits".
* C-20 to C-23 (RwEnvironment's class comment, its "Threads" with the
  R7 sentence) and C-34 to C-36 (Action.run()'s first paragraph): as at
  `214ee9bf`, word for word, but the link to the guide's "Errors"; the
  first pass had merged a sentence of the first and reworded the
  second.
* The refusal before a transaction's checks (DbException, "A refusal"):
  DbFailedException says it again, with a link to DbException, its home.
* D-46, D-49 (setStartupDistanceInMb()): the instruction "call it right
  after start()" and "DatabaseBuilder has no method for it" again; "may
  use 200 to 1000".
* D-59 (getFirstAvailableLookupTime()): "While such a job runs" again.
* D-41: "The cost is lower for a long duration" again.
* D-12: "Stop or close each Database that is started, once it is no
  longer used", as stop() said.

The statements are in four groups of files, each with its Found and Left
alone at its end; the entry's readme collects them.

* A: DbObject, the value classes, DataFormatException,
  ObjectCreationException (A-1 to A-64).
* B: DatabaseBuilder, Time, Limits, Clock and the start's exceptions
  (B-1 to B-80).
* C: the index builders, WBuilder, RwEnvironment, Action, Transaction
  and the exceptions of bergdb.pub.util (C-1 to C-83).
* D: Database (D-1 to D-67), Connection (N-1 to N-50), package.html and
  the overview (P-1 to P-12).

## Group D: Database, Connection, package.html, the overview

### Database: the class comment

- D-1. One database at a time has a directory: start another database on the same
  directory only after the first is closed, when its close() has returned; until then a
  start there is refused. In this process, a start at the directory's path is refused
  until the database has closed, also when the directory was deleted and made again since
  (in another process the lock on bergdb.lock refuses it). Before: Database (class, first
  paragraph); stop()
  ("Start another database ... only after this one is closed"); stop() ("In this process,
  a start at the directory's path is refused until this database has closed");
  DatabaseBuilder.start() ("One database at a time", in full). Home:
  DatabaseBuilder.start(). Elsewhere: Database (class, "The directory", a clause and a
  link). dup (four places, now two)
- D-2. "Errors": the sound environment BergDB assumes; checksums a best effort; only a cut
  tail is recovered; what fails the database (I/O error or corrupt data, an Error while
  it reads, runs a transaction or syncs or on its own threads, any exception after a
  transaction's checks). Before and home: Database (class, "Errors"), kept word for word.
- D-3. A failed database does no more work; the call throws the Error as it is, else a
  DbFailedException; every later read and transaction throws DbFailedException with the
  first failure as cause; nothing more written; synced transactions safe; stop(),
  close() and sync() still work; end the process; the next start recovers as after a
  crash; an in-memory database is lost; -XX:+ExitOnOutOfMemoryError is the advice.
  Before: Database (class, "Errors"); DbFailedException (class, second paragraph, the same
  statements in other words); Connection's and WBuilder's @throws DbFailedException ("it
  then refuses every transaction and read until it is restarted", six places); Connection
  (class, last paragraph); package "Good to know". Home: Database (class, "Errors"), word
  for word. Elsewhere: DbFailedException (a sentence and a link, group C); each @throws
  DbFailedException (the condition and a link to "Errors"); Connection (class) and the
  package (a clause and a link). dup
- D-4. Everything else fails only the call: a refused transaction, an expired lookup
  time, a bad argument; a read value's conversion fails only that call. Before and home:
  Database (class, "Errors"), word for word.
- D-5. "The files": a start recovers a cut tail and cannot tell it from a larger cut; a
  last stream file deleted, emptied or cut while stopped loses its transactions without
  an error, synced ones too; other deletions or cuts refused; files before a gap deleted
  if the database's, else refused (028-66); another database's first file or created.txt
  refused (028-81); copy, move or restore the stopped database's files together. Before
  and home: Database (class, "The files"), word for word. Elsewhere: Database.sync() (a
  clause); DatabaseBuilder.start() (a clause).
- D-6. "The directory": delete, move or replace the directory only after close() has
  returned; a database whose directory goes fails, at the latest at its next stream file;
  what it wrote after is lost; the check before and after a file step; the window that is
  not prevented and its effects; otherwise it writes nothing into another directory at
  the path (021-20, 021-24). Before: Database.stop() (last paragraph). Home: Database
  (class, "The directory"), the sentences moved unchanged but the one of D-1.
- D-7. "A backup of a running database" (028-62, UB-6): how to copy a running database's
  files, what the copy holds, the cases of a file deleted by reclaim, not on Windows.
  Before and home: Database (class), word for word.
- D-8. "What a crash keeps" (U13-3): transactions in commit order, a record each; a crash
  keeps a prefix, each whole or not at all; sync() returns when the stream is durable up
  to its transaction, and every transaction before it, from any connection;
  Connection.sync() waits for its connection's last. Before and home: Database (class),
  word for word. Elsewhere: Connection.sync() (its own condition).
- D-9. A power loss must leave a cut tail; the file storage forces each append; zeros of
  APFS at most 8 MB left out; other files' bytes refused by the IDs and checks; a tail
  that is not the stream's records refused with a StreamFormatException naming P; how to
  cut the stream at P. Before and home: Database (class), word for word. Elsewhere:
  DatabaseBuilder.start() (@throws, a clause).
- D-10. A full disk fails the database; nothing inside frees space; free space or copy the
  stopped database; a start may write and be refused; leave room. Before and home:
  Database (class), word for word. Elsewhere: DatabaseBuilder.start() (its own case).
- D-11. "Interrupts" (005-46): an interrupt never fails the database; the three waits that
  it ends (sync(), Job.join(), a transaction waiting to rerun); maintain()'s case
  (028-90); every other call ignores it; the flag is set on return. Before and home:
  Database (class), word for word (the heading set in bold as the others). Elsewhere:
  sync(), maintain(), Connection's put(), delete(), rw(), sync(), WBuilder.execute(),
  Transaction.sync() (each its own case and a link).
- D-12. Stop or close each started database: nothing else stops it, not even the garbage
  collector (005-55); one not stopped keeps its threads, files, buffer and memory until
  the JVM exits; what it committed is still written within the buffer time; at the JVM's
  exit what is buffered is lost, as in a crash. Before: Database (class, "Stop or close
  each Database ... nothing else stops it"); stop() (the paragraph "stop() or close() must
  be called"); stop() (U10-9: "A program that ends without stop() or close() loses what is
  still in the buffer"); package "Good to know"; the overview. Home: Database (class,
  "Stop or close each Database"). Elsewhere: the package and the overview (a clause).
  dup (three places in Database, now one)
- D-13. stop() returns at once; close() waits until the database is closed. Before:
  Database (class); stop(); close(); package "Good to know". Home: stop() and close();
  the class keeps the clause. dup
- D-14. Database is AutoCloseable (005-59): try-with-resources closes it, also when the
  block throws; the example. Before: Database (class); close(). Home: Database (class)
  with the example; close() keeps its own sentence (AutoCloseable's close() without the
  checked exception). dup
- D-15. What a started database holds (026-07; U10-2): one thread, three open files (a
  file database), its write buffer: 64 KiB at the start whatever its data, startup
  distance and budget; grows with the write rate up to 10 MB; shrinks back after 2 s with
  nothing to write; about 0.7 MB of heap for a small file database, 1.7 MB for a memory
  database; a closed database releases its buffer. Before: Database (class, the
  paragraph "Stop or close"); stop() (U10-9, "64 KiB to 10 MB of heap as the writes
  need"); setStartupDistanceInMb() (last paragraph, in full); close() (U10-3); package
  "Good to know". Home: Database (class, "What a started database holds"). Elsewhere:
  close() (its own U10-3); setStartupDistanceInMb() (a clause and a link); the package (a
  clause and a link, now to the class comment). dup (four places, now one in full)
- D-16. The write buffer and the buffer time (U10-9): a returned transaction is in the
  buffer; the database's thread writes it at 2.5 MB, when a sync() waits, or after the
  buffer time, 50 ms; with a file storage durable once written; a busy disk can make
  that longer; neither is a setting in this release. Before: stop(). Home: Database
  (class, "The write buffer and the buffer time"), moved word for word but the repeated
  buffer size (D-15) and the repeated loss at exit (D-12).
- D-17. A setting that changes the stream's bytes (the retain duration, the startup
  distance) is kept in the stream: its call commits a small transaction of the database's
  own, a start reads it, a restart keeps it (015-87); one that does not (the cache size)
  lasts for the run. Before: setRetainDuration(); setStartupDistanceInMb();
  setCacheSizeInMb() (the same rule in three places). Home: Database (class,
  "Settings"). Elsewhere: each setter (a clause and a link). dup

### Database: the methods

- D-18. getStartupInfo(): information about the startup. Before and home: the method.
- D-19. stop(): stops without waiting (005-35); no transaction or read starts after it; a
  commit that has begun completes; every returned transaction is then written and the
  files closed in the background, typically within a second, also when main returns.
  Before and home: stop().
- D-20. close() reports a failed flush or storage close (005-73, F5). Before: stop() (two
  sentences, "close() also waits", "Call close() to wait for completion and report a
  failed flush"); close(). Home: close(). Elsewhere: stop() (one clause). dup
- D-21. After stop(), System.exit() and stop() in a shutdown hook can lose returned
  transactions; call close() there (U10-4). Before: stop(); package "Good to know". Home:
  stop(), word for word. Elsewhere: the package (a clause).
- D-22. Call sync() before stop() when the transactions must be durable when stop()
  returns; with a file storage sync() waits until they are forced to the device. Before
  and home: stop(), word for word.
- D-23. Only the first call of stop() has an effect; it may be called several times from
  threads that do not synchronize. Before and home: stop() (reworded: "OK to call
  multiple times from multiple unsynchronized threads ... idempotent method").
- D-24. What a stop refuses (U3-1, U3-5; 028-83, UA-10; 028-90): a call in another thread
  that has not begun its commit throws IllegalDbStateException, nothing written, the
  database not failed; an rw() whose action runs; a put(), delete() or execute() before
  its commit, also when its own reads meet the storage closing (StreamIoException as
  cause); maintain() (its parts kept, close() reports what is not durable); reads and a
  scan's iterator; a read may throw a StreamIoException instead. Before: stop(); close()
  (a clause); package "Good to know" (a clause); maintain() (@throws, a clause);
  Connection.rw() (@throws, a clause). Home: stop(), word for word.
- D-25. After stop(), which calls throw IllegalDbStateException and which are taken
  (U15-3). Before: stop(); close() (a clause). Home: stop(), word for word.
- D-26. close(): waits until closed; every returned transaction written, forced with a
  file storage; files closed; threads ended; also when stop() or another close() began
  it; it waits for a commit that has begun, not for another call; after it, as after
  stop(); sync() returns unless the close failed; safe to call several times; a closed
  database holds little heap (U10-3). Before and home: close(), word for word but the
  first sentence split in two.
- D-27. close() throws StreamIoException for a failed final flush or storage close, also
  after stop() or an earlier close(), and for an earlier unreported storage failure (the
  buffered transactions are lost); a failed database's close returns normally. Before and
  home: close(), word for word.
- D-28. connection(): the same object at each call in a thread, a different one in each
  thread. Before: connection(); Connection (class); package "Good to know". Home:
  connection(). Elsewhere: Connection (class), the package (clauses). dup
- D-29. connection() sets the connection's requested lookup time to Time.MAX at each call,
  also while a caller reads a frozen or an earlier state through it; code that reads at a
  lookup time keeps its connection or uses newConnection()'s (U3-8). Before:
  connection(); Connection (class, in full). Home: connection(). Elsewhere: Connection
  (class, a clause). dup
- D-30. The database holds the calling threads weakly; an ended thread's connection goes
  at a later call (015-60). Before and home: connection().
- D-31. connection() throws IllegalStateException while another thread is in a call of
  the thread's connection (021-22). Before: connection(); Connection (class, "Threads").
  Home: Connection (class, "Threads"); connection() keeps its @throws.
- D-32. newConnection(): a new object, never returned by another call; lookup time
  Time.MAX; for a second connection in a thread. Before: newConnection(); Connection
  (class); package "Good to know". Home: newConnection(). Elsewhere: Connection (class),
  the package (clauses). dup
- D-33. sync(): waits until the last committed transaction is durable by the ordinary
  rules; durable means a crash or power loss keeps it, damage to the files may not; its
  DbException cases (faulty; interrupted, the transaction committed and the flag set;
  stopping or stopped before durable: "Storage is closing.", close() still writes it;
  returns if durable, also after close()); DbFailedException. Before and home: sync(),
  word for word. Elsewhere: sync(SyncLevel), Connection.sync(), Transaction.sync()
  ("as for sync()").
- D-34. sync(SyncLevel): the same for a sync level; IllegalArgumentException for null
  (020-25). Before and home: sync(SyncLevel), unchanged.
- D-35. currentTime(): less than the time of any executing or future transaction, at
  least the last completed one's; these promises hold for the session; after a restart
  with a clock that stands still or was set back a transaction can get a time at or
  before it (Q5; 028-74); a durable committed transaction's time holds across restarts.
  Before: Database.currentTime(); Connection.currentTime() (the same text, word for word).
  Home: Database.currentTime(), unchanged. Elsewhere: Connection.currentTime() (one
  sentence and a link). dup
- D-36. getRetainDuration(): the value kept in the stream as last set, or Duration.MAX.
  Before and home: the method, unchanged.
- D-37. setRetainDuration(): the time for which earlier states should stay available; a
  new database keeps them forever (Duration.MAX) until it is called. Before and home:
  setRetainDuration().
- D-38. Duration.MAX is a valid setting: old states kept forever, the stream grows without
  bound also when data is deleted; the duration can be decreased later, while the
  database runs. Before and home: setRetainDuration() (last paragraph, now the first).
- D-39. The retain duration need not and cannot be given to the DatabaseBuilder; in force
  when the method returns; a call with the value in force writes nothing; a crash before
  it is durable can undo it, and reclaim then cuts by the earlier value (U6-3). Before
  and home: setRetainDuration().
- D-40. After an increase the available duration grows until it reaches the setting;
  getFirstAvailableLookupTime() gives the span now. Before and home: setRetainDuration().
- D-41. A finite duration makes reclaim rewrite and cut; its measured cost (011-04).
  Before and home: setRetainDuration(), word for word.
- D-42. Reclaim works in iterations (011-04, U3-9, 024-32): when one begins, what it
  rewrites, when the stream is cut; nothing is cut before about four times the startup
  distance; a database not written to does nothing by itself; maintain(). Before and
  home: setRetainDuration(), word for word.
- D-43. What stays on disk (U6-2) and its measured figures; the retain duration bounds
  what stays readable, not the size on disk. Before and home: setRetainDuration(), word
  for word. Elsewhere: setStartupDistanceInMb() (a clause); Database (class, full disk, a
  clause).
- D-44. setRetainDuration() throws IllegalArgumentException for null or under one
  second, IllegalDbStateException when stopping or stopped, DbFailedException when
  failed; the duration then unchanged. Before and home: the method, unchanged.
- D-45. getStartupDistanceInMb(): the setting, the target size, not the section's present
  length. Before and home: the method, unchanged.
- D-46. setStartupDistanceInMb(): the startup section, the part that a start reads
  (005-49), set while the database runs (005-53); a new database has 50 MB; this method
  is the only way to set another, right after start(), also the creating one; the
  DatabaseBuilder has none (028-13). Before: setStartupDistanceInMb(); DatabaseBuilder
  (class). Home: setStartupDistanceInMb(). Elsewhere: DatabaseBuilder (class, a clause).
  "since release 2026.6" removed (history).
- D-47. The value is clamped to 5 to 1000 MB; the getter gives the value set; in force
  when the method returns; a KV of 4 bytes; a call with the setting in force writes
  nothing; a crash before it is durable can undo it (U6-3). Before and home: the method.
- D-48. The startup section follows the setting as transactions are committed (007-06,
  007-07); without commits it does not move; a larger distance writes fewer bytes a put,
  starts more slowly, cuts later and keeps more on disk. Before and home: the method,
  word for word.
- D-49. Advice and measured start times (005-38, 011-04, 006-19, 007-05, U13-7),
  including a transaction larger than the startup distance. Before and home: the method,
  word for word.
- D-50. The startup distance, not the cache budget, sets the heap a database needs: 2 to
  3 times the startup distance must be kept; a start needs about twice it above that
  (006-19, 019-45); the catalogue figures (U4-2); for a small heap set a small startup
  distance right after the creating start. Before: setStartupDistanceInMb();
  DatabaseBuilder.cacheSizeInMb() (the same heap figure, 110 to 160 MB, and the same
  advice). Home: setStartupDistanceInMb(), word for word. Elsewhere:
  DatabaseBuilder.cacheSizeInMb() (its own U4-1 figure, the advice as a clause and a
  link). dup
- D-51. Until release 2026.6 the buffer was 10 MB from the start (a small file database
  held 11 MB; 48 filled 512 MB). Before: setStartupDistanceInMb(). Removed: history of an
  earlier release, not a statement of this release's contract; recorded in U10-2 and
  026-07.
- D-52. setStartupDistanceInMb() throws IllegalDbStateException when stopping or
  stopped (the setting unchanged), DbFailedException when failed. Before and home: the
  method, unchanged.
- D-53. getCacheSizeInMb(): the budget, not the memory the cache holds. Before and home:
  the method, unchanged.
- D-54. setCacheSizeInMb(): sets the budget while the database runs (005-52), as the
  builder at start, clamped the same way (4 to 100,000); in force when it returns.
  Before: setCacheSizeInMb(); DatabaseBuilder.cacheSizeInMb(). Home: the builder for the
  range and the default, setCacheSizeInMb() for the change while running. dup (the range
  stated in both, now in the builder)
- D-55. After a decrease, eviction in batches of at most 2 ms started by the call, commits
  and reads, until the memory held is at most the budget; reads may wait at most 2 ms a
  batch; a commit's own reads do not wait, and it runs one batch at its end; the memory
  may rise until then. Before and home: setCacheSizeInMb(), word for word.
- D-56. What must be kept is never evicted and may exceed the budget; a budget below it
  makes reads go at the pace of eviction (U4-1). Before: setCacheSizeInMb();
  DatabaseBuilder.cacheSizeInMb() (in full). Home: DatabaseBuilder.cacheSizeInMb().
  Elsewhere: setCacheSizeInMb() (a clause and a link). dup
- D-57. The cache setting is for this run only; a restart takes the builder's value or
  its default (a fifth of the JVM's maximum heap); after stop() it only sets the value.
  Before: setCacheSizeInMb(); DatabaseBuilder.cacheSizeInMb() (the default). Home:
  setCacheSizeInMb() for the run; the builder for the default. dup (the default)
- D-58. getFirstAvailableLookupTime(): the earliest lookup time available now; a read at
  an earlier one throws LookupTimeNotAvailableException. Before:
  getFirstAvailableLookupTime() (first and last paragraphs); Connection.setLookupTime();
  Connection's @throws; LookupTimeNotAvailableException. Home:
  getFirstAvailableLookupTime(). Elsewhere: a clause and a link.
- D-59. Before reclaim's first cut it is Time.units(0); it moves only when reclaim decides
  a cut at a commit with a finite retain duration; without commits it stays, also over a
  restart; the index jobs' commits move it too, also right after a start (028-83).
  Before and home: getFirstAvailableLookupTime(), word for word. Elsewhere:
  deleteIndex() (a clause).
- D-60. Within a run it only moves forward; a restart after a crash can give an earlier
  time (U6-4); after stop() or close() the restart keeps it. Before and home:
  getFirstAvailableLookupTime(), word for word.
- D-61. The time can move while a read runs: an accepted read may fail; the database and
  other reads not affected; lookups are guaranteed for [now - retain duration, now] when
  the time is moved; a longer read may expire; retry with a later lookup time. Before:
  getFirstAvailableLookupTime(); Connection.setLookupTime() (in other words, "A reader
  that needs a state older than the retain duration must not rely on it"). Home:
  getFirstAvailableLookupTime(), word for word. Elsewhere: Connection.setLookupTime() (a
  clause and a link). dup
- D-62. maintain(int budget): the whole comment (028-75, UA-1 to UA-8, 028-83, 028-90,
  R7). Before and home: maintain(), unchanged, word for word.
- D-63. getStreamSize(): the size of the stream kept; exact and free; the storage may hold
  more until a cut's files go (UA-1, UB-1); files on disk may differ between runs; what
  it holds with a finite retain duration. Before and home: getStreamSize().
- D-64. After maintain()'s calls the stream keeps at least about 200 kB, a meta block
  distance, also in a new or nearly empty database (028-83, UA-8). Before: maintain() (in
  full); getStreamSize() (in full). Home: maintain(). Elsewhere: getStreamSize() (a
  clause and a link). dup
- D-65. indexBuilder(): the builder of a user index; the name's rules; existence checked
  at start(). Before and home: the method, unchanged.
- D-66. deleteIndex(): one transaction; the entries removed in the background, ended by a
  stop and resumed by the next start; may let reclaim cut; a build ends FAILED
  "deleted"; a scan at an earlier time still works until the cut; a crash before it is
  durable can undo it. Before and home: the method, unchanged.
- D-67. indexJob(): the job of the build in this process, or a resumed one; ACTIVE with
  count 0 for an index active at the start; a failed build's join() throws each time.
  Before and home: the method, unchanged.

### Connection

- N-1. A connection gets, puts, deletes, runs w() and rw() transactions and scans, at its
  lookup time; used by one thread at a time. Before: Connection (class, first paragraph,
  "Given a Connection, get operations [c.get(..)] ..."). Home: Connection (class).
- N-2. "Threads" (021-22): a call while another thread is in a call of the connection
  throws IllegalStateException and does nothing; which calls; a nested call of the same
  thread is taken; iterators likewise; a shared WBuilder; an rw() environment from
  several threads. Before: Connection (class); package "Good to know"; WBuilder;
  RwEnvironment; Database.connection(). Home: Connection (class, "Threads"), word for
  word. Elsewhere: clauses and links.
- N-3. Each thread uses its own connection, the one Database.connection() gives; another
  from Database.newConnection() for a second view, which the thread keeps (U3-8). Before:
  Connection (class); Database.connection(); newConnection(); package. Home: Connection
  (class) for the rule, Database's methods for what they do (D-28, D-29, D-32).
- N-4. The key format (015-49): starts with '/', at least one more character, no '/' at
  the end, no "//", no lone surrogate; every call that takes a key refuses another and
  null with IllegalArgumentException. Before: Connection (class, "Keys"); Limits.checkKey;
  package "Strings" (a lone surrogate in a key). Home: Connection (class, "Keys").
- N-5. A put or a delete refuses a key over 111 bytes as stored, its UTF-8 and one byte
  more for each '/' (L2); Limits.keyBytes() counts, Limits.checkKey() checks. Before:
  Connection (class, "Keys", twice: the limit, and again in the sentence on shared
  nodes); package "Limits" (home of the limit); Limits; put(); delete(); WBuilder. Home:
  package "Limits". Elsewhere: Connection (class, once now), the methods' @throws. dup
  (the count of a key's bytes stated twice in "Keys", now once)
- N-6. A key's costs (U13-1; 024-08, sections 5, 7, 8): key nodes of 7 bytes; the measured
  stream bytes and heap; shared starts; a cache budget below the data; keep keys short.
  Before: Connection (class, "Keys"); package "Good to know" (a clause). Home: Connection
  (class, "Keys"), word for word but the repeated count of a key's bytes.
- N-7. Strings: every string stored as well-formed UTF-8; a String with a lone surrogate
  refused. Before: Connection (class, a clause); package "Strings" (home). Unchanged.
- N-8. Objects: the Data Object class; a put exact, a null field left out; a get best
  effort, an absent field as the constructor set it. Before: Connection (class, a summary
  and links); get() (first paragraph, in other words); package "Objects", "Null and absent
  fields" (home). Home: the package. Elsewhere: Connection (class) and get() (a clause
  and links). dup
- N-9. After a DbFailedException or an Error, end the process. Before: Connection (class);
  Database "Errors" (home). Unchanged clause.
- N-10. setEnableKeyReplace(): disabled by default, also for Database.connection()'s
  connection until enabled there; disabled, "${transactionTime}" is part of the key
  (U1-4). Before and home: the method (last paragraph, now the first).
- N-11. Enabled, "${transactionTime}" in a put's key is replaced by the transaction's time
  as 18 digits (U1-3); keys in the order of their times; for put(), a WBuilder's puts and
  an rw() action's puts (I-6); read when put(), w() or rw() is called; a delete's key
  taken as written (019-15); in an object key only in the name, else
  IllegalArgumentException (X1); another suffix is replaced anywhere. Before: the method;
  WBuilder.put() (a clause); RwEnvironment.put() (a clause). Home: the method.
- N-12. The transaction time is unique for every transaction and strictly increasing, a
  transaction ID. Before: setEnableKeyReplace(); Transaction.getTime() ("unique among all
  transactions"); Clock. Home: Transaction.getTime() for uniqueness; the method keeps the
  sentence for its consequence. dup (kept in both, as each is the base of a rule of its
  own)
- N-13. Two puts of one transaction at a key with "${transactionTime}" are one key, the
  last counts (U1-6); a transaction that also writes the replaced key is refused at the
  commit with a DbException (024-16); one operation a key. Before: the method;
  WBuilder.execute(); rw() (@throws, a clause). Home: the method.
- N-14. getEnableKeyReplace(). Before and home: the method, unchanged.
- N-15. setLookupTime(): sets the requested lookup time of get(), exists(), useIndex(),
  usePrimary(); default Time.MAX; a time after the last transaction reads at the last
  transaction's time. Before and home: the method.
- N-16. A read at lookup time t sees the transaction of time t, and one at t - 1 does not
  (U1-7). Before and home: setLookupTime(), word for word.
- N-17. setLookupTime() and freezeLookupTime() undo each other (Q2). Before:
  setLookupTime(); freezeLookupTime(). Home: both, one sentence each, as before.
- N-18. A lookup time before the first available one cannot be read: the read throws
  LookupTimeNotAvailableException; this can happen to a read that has started, and to
  later reads at the same time, when reclaim cuts; retry later. Before: setLookupTime() (in
  full); freezeLookupTime(); get() and exists() (@throws); Database (D-58, D-61). Home:
  Database.getFirstAvailableLookupTime(). Elsewhere: setLookupTime() (a clause and a
  link). dup
- N-19. setLookupTime() throws IllegalArgumentException for null (U1-12). Before and home:
  the method, unchanged.
- N-20. getLookupTime(): Time.MAX by default, t after setLookupTime(t); after
  freezeLookupTime() Time.MAX until the next read, then the frozen time (Q3). Before and
  home: the method, unchanged.
- N-21. freezeLookupTime(): sets Time.MAX; the next read (get, exists, useIndex,
  usePrimary) sets the time it read at; later reads read there until setLookupTime() or
  another freeze; each call freezes anew, also after setLookupTime(t) (3.6, Q2); for one
  consistent state over several reads. Before: freezeLookupTime(); exists(), useIndex(),
  usePrimary() (each a clause). Home: freezeLookupTime(). Elsewhere: the reads (a
  clause). dup (useIndex() restated the list of reads; now "as get() is")
- N-22. The frozen state stays readable for the retain duration; after that, reads at the
  frozen time may throw LookupTimeNotAvailableException. Before: freezeLookupTime()
  ("throw"). Home: freezeLookupTime(). Found: F-D-1.
- N-23. Connection.currentTime() gives Database.currentTime()'s time, with its promises.
  Before: Connection.currentTime() (a copy of Database.currentTime()'s text). Home:
  Database.currentTime() (D-35). dup
- N-24. exists(): a read like get(), at the lookup time; freezes as a first read (015-48);
  its effect on transactionInfo(); its exceptions. Before and home: the method, unchanged
  but the DbFailedException text (D-3).
- N-25. get(): the value at the key as the caller's class, or null; a String decoded from
  UTF-8; a byte[]; a Data Object class converted best effort (020-09). Before: get()
  (first paragraph and @param clazz, in other words twice); package "Objects". Home:
  get() for the classes it takes, the package for the conversion. dup (@param clazz now
  lists the classes once, the first paragraph says what each gives)
- N-26. A primitive or a wrapper reads the field "p", an array class the field "array";
  of any stored object; null without it (5.9, U12-7). Before and home: get(), word for
  word.
- N-27. A byte[] returned is the database's own array: do not change it; copy it first
  (015-47). Before: get(); ReadInterface.get(); RwEnvironment.get(); useIndex() and
  usePrimary() (@param type). Home: get(), word for word. Elsewhere: clauses and links.
- N-28. Object.class gives a DbObject, a String at ".txt", else bytes; a guess; how an
  object of format 1 is told and refused (020-08, section 3). Before: get(); package
  "Objects" (a clause). Home: get(), word for word.
- N-29. get()'s exceptions: DbException and IllegalDbStateException; DbFailedException;
  IllegalArgumentException for a bad key or null clazz; DataFormatException for
  ill-formed UTF-8 (021-06); ObjectCreationException for a class that is not a Data
  Object, a constructor that throws, a value that is no stored object, never for a value
  that does not fit (5.2); LookupTimeNotAvailableException (U6-6), an
  IllegalArgumentException. Before and home: get(), unchanged but DbFailedException
  (D-3).
- N-30. get() returns null with no entry, or for "p"/"array" absent. Before and home:
  get(), unchanged.
- N-31. transactionInfo(): the transaction that wrote the last value retrieved by get():
  its time and the user's KVs (R22-1); a get() with no entry does not change it; exists()
  counts as a get(); a constructor's reads are not described (U11-5); each call reads the
  storage. Before and home: the method.
- N-32. With reclaim, the original transaction is given, not reclaim's (021-17), when at or
  after the first available time; before it only while not removed or rewritten. Before
  and home: transactionInfo(), word for word.
- N-33. The walk of a key's versions (U5-11). Before and home: transactionInfo(), word for
  word.
- N-34. transactionInfo()'s exceptions: IllegalStateException (no value retrieved, or the
  transaction still being stored); DbFailedException; LookupTimeNotAvailableException;
  DbException for a copy mark that is no copy (021-17, 031-06). Before and home: the
  method, unchanged but DbFailedException (D-3).
- N-35. put(): puts a key-value entry, overwrites one, in a transaction of its own run in
  the method. Before and home: put().
- N-36. put()'s object: not null; a byte[] copied at the put; strings stored as
  well-formed UTF-8; an object only at an object key; a large object needs 4 to 5 times
  its size of heap, an OutOfMemoryError in its transaction fails the database. Before:
  put() (@param); WBuilder.put(); package "Objects". Home: the package for the rules,
  put() keeps its @param as before.
- N-37. A transaction is refused with a DbException, nothing written, the database goes
  on: over a limit (500 operations, 56 KiB of keys, 32 MiB; L-limits, 024-17); too large
  for a record (over 1,879,048,178 bytes, 005-17); stopping or stopped; how the size is
  counted (U13-2); interrupted while waiting to rerun after a conflict. Before: put()
  (@throws, in full); delete(), rw(), WBuilder.execute() ("as for put()"); package
  "Limits". Home: put() for the record size and the count, the package for the limits.
  Unchanged.
- N-38. put()'s IllegalArgumentException and DataFormatException. Before and home: put(),
  unchanged.
- N-39. delete(): a transaction of its own also when no entry has the key; the value
  stays readable at earlier lookup times until reclaim cuts them (U1-11); its exceptions.
  Before and home: delete(), unchanged but DbFailedException (D-3).
- N-40. w(): a new builder at each call, for one transaction. Before and home: w(),
  unchanged.
- N-41. rw(): runs the action, returns the transaction once committed; the action may run
  more than once; results through outputs. Before and home: rw(), unchanged.
- N-42. A conflicting transaction is rerun after 10 ms, doubling to 640 ms; under
  overload it may never commit (015-88). Before and home: rw(), word for word.
- N-43. A call of a Connection or the Database inside the action is a transaction of its
  own, made again at each run (U11-4). Before: rw(); Action.run(). Home: rw(), word for
  word.
- N-44. An action's code is conservative and limited (010-R7). Before: rw(); Action.run();
  RwEnvironment (class); package "Read, then write"; Database.maintain() (a clause).
  Home: rw(), word for word (Frans's decision of 2026-11-30). Elsewhere: Action.run(),
  RwEnvironment and maintain() keep their own sentences word for word; the package its
  clause.
- N-45. An action that outlives the retain duration may make rw() throw
  LookupTimeNotAvailableException, nothing written; a new rw() is the way out (UA-3).
  Before: rw() (a paragraph and its @throws); Action.run(); package. Home: rw(), word for
  word.
- N-46. What the action throws, but an Error, rw() throws as it is, nothing written.
  Before: rw(); Action.run(). Home: Action.run() (group C); rw() keeps its sentence.
- N-47. rw()'s exceptions (IllegalArgumentException, DbException, DbFailedException,
  DataFormatException, LookupTimeNotAvailableException). Before and home: rw(), unchanged
  but DbFailedException (D-3).
- N-48. useIndex(): the definition read at the lookup time, resolved to t at the call; the
  index must exist and be active at t; iterators read at t until the first available
  time passes t; a read for freezeLookupTime(); no change of transactionInfo(); its
  exceptions. Before and home: useIndex(), unchanged but the freeze sentence (N-21).
- N-49. usePrimary(): one directory's keys in key order, at the lookup time resolved at
  the call; a read for freezeLookupTime(); its exceptions. Before and home: usePrimary(),
  unchanged.
- N-50. Connection.sync() and sync(SyncLevel): wait for the last transaction started
  with this connection; their exceptions, as for Database.sync(). Before and home:
  Connection's sync(), unchanged.

### package.html (bergdb.pub) and the overview

- P-1. The examples of the package page and the overview's first program. Before and
  home: the package and the overview, unchanged.
- P-2. "Good to know": a digest of rules for a new user, each a clause and a link to its
  home. Before: the package. Home of each rule: as linked. Changed: the write buffer's
  bullet (now a clause linking to Database, "What a started database holds", D-15) and
  the index build's bullet (now a clause linking to IndexBuildException, group C).
- P-3. "Limits": a key 111 bytes, a value 8 MiB, an index entry's levels 111 bytes, a
  transaction 500 operations, 32 MiB, 56 KiB of keys; a later release may raise them.
  Before: the package (home); Limits; Connection; WBuilder; put(). Home: the package,
  unchanged.
- P-4. "The API and its jar": the Pub API and the Core API, what is API, the node size 30
  (026-08). Before and home: the package, unchanged.
- P-5. "Strings" (021-04). Before and home: the package, unchanged.
- P-6. "Objects": what an object is; the stored format and its seven types. Before: the
  package (the types, the numbers, a name's 1 to 255 bytes, 16 levels); DbObject ("The
  model", the same in full). Home: DbObject ("The model"). Elsewhere: the package (the
  seven types and the Java types each takes, and a link). dup. "Every NaN is one value,
  its payload not kept" moved into DbObject's table, where "its payload not kept" was
  missing.
- P-7. "Objects": format 1 not read; an object only at an object key and the suffix rule
  (U5-8); the Data Object class rules (V1 to V9, X3); a put exact and its refusals
  (021-23); a large object's heap (U12-2); a get best effort and its conversions (5.4 to
  5.7, U5-7, U12-5, U12-6, U12-8); a read-modify-write (I-4); null elements (U5-3).
  Before and home: the package, unchanged.
- P-8. "Null and absent fields". Before and home: the package, unchanged.
- P-9. "Encryption": none since 2026.4; why; what to use; start() refuses an encrypted
  database. Before and home: the package, unchanged.
- P-10. "The package's dependencies". Before and home: the package, unchanged.
- P-11. The overview: what BergDB is, the first program, create() and open(), close or
  stop every database, where to read more. Before and home: the overview, unchanged.
- P-12. bergdb.pub.util's package.html. Before and home: unchanged.

### Found (group D)
- F-D-1. Connection.freezeLookupTime() said that after the retain duration "reads at the
  frozen time throw LookupTimeNotAvailableException". Database.getFirstAvailableLookupTime()
  says that the first available time moves only when reclaim decides a cut, at a commit,
  and that "states older than the retain duration stay readable meanwhile"; so does the
  code: `Reclaim` sets the time only in `applyCut()`, the cut that a record decided, and
  at a start (`initFromDb()`). Changed to "may throw", the statement the code supports.
- F-D-2. package.html says "memory() gives a database in memory, gone when it closes";
  DatabaseBuilder.start() says that once that database has closed, the same builder can
  start a database on its closed stream and read its data (DatabaseBuilderImp
  `refuseStreamInUse()`). The package's sentence holds for a new memory(); not changed
  (found by group B as F-B-2).

### Left alone (group D)
- maintain(int budget): Frans's decision text of 2026-11-30 (028-75) and the texts of
  028-83, 028-84 and 028-90 in it; kept word for word.
- The durability, crash and recovery text of Database ("Errors", "The files", "A backup",
  "What a crash keeps", the power loss, the full disk, "Interrupts", sync(), close(),
  stop()'s first paragraph): kept word for word; only repetition removed (D-12, D-15,
  D-16, D-20).
- The measured figures at their homes (setRetainDuration(), setStartupDistanceInMb(),
  Connection's "Keys"): kept, as a reader sizes a database by them.
- package.html's examples, rules and "Good to know" but two bullets: the page is the
  digest for a new user, and each rule there is either its home or a clause with a link.
- The overview and util/package.html: short, each statement once.
- Connection.java's trailing block comment (its log of 2012 to 2014 and a discussion): a
  code comment, not Javadoc.


## Group A: DbObject, the value classes, DataFormatException, ObjectCreationException

### DbObject

- A-1. A DbObject is a stored object: an immutable set of named, typed fields, in the
  stored object format, format 2 (020-07). Before: DbObject (class). Home: DbObject
  (class).
- A-2. A get as DbObject.class gives the stored object exactly, whatever class put it.
  Before: DbObject (class); package "Objects" (last sentence). Home: DbObject (class).
  Elsewhere: package "Objects" (a clause and a link). dup
- A-3. A put of a DbObject checks its bytes by the format's full check and stores a copy
  of them as they are. Before: DbObject (class, "The bytes"... "stores its bytes as they
  are"; "Immutable": "checks ... stores a copy"). Home: DbObject (class, first paragraph).
  dup (two paragraphs of one comment, now one sentence)
- A-4. An object has no schema: the fields of two objects are independent. Before and
  home: DbObject (class).
- A-5. The format is the same in every language, not a detail of Java. Before and home:
  DbObject (class).
- A-6. A field's name: 1 to 255 bytes of well-formed UTF-8, unique in its object. Before:
  DbObject (class, "The model"); package "Objects"; DbObject.Builder (refusal). Home:
  DbObject (class, "The model"); Builder keeps its refusal. dup with the package (P-6:
  now a link).
- A-7. The seven types and their type chars; one integer type, 64 bits, Java's byte to long
  each stored in the fewest bytes; double IEEE 754, every NaN one value, -0.0 kept;
  string well-formed UTF-8; bytes any. Before: DbObject (class, the table); DbArray
  (class, a second table of the element types); DbValue (class, "the one integer, 64
  bits"); DbLong, DbDouble (classes, their own type); package "Objects". Home: DbObject
  (class, "The model"). Elsewhere: DbArray and DbValue (a link to "The model"); DbLong,
  DbDouble, DbBoolean, DbString, DbByteArray keep their own type's char and encoding.
  dup (the DbArray table removed)
- A-8. 'z' is not a type: getType() gives it for an absent field. Before: DbObject
  (class); getType(). Home: getType(); the class keeps the sentence in the model. dup
  (kept as one sentence in each: the class's list of what is not a type, the method's
  return)
- A-9. INT, 'i', is not a stored type: an integer within int's range, for has() and
  getInt(). Before: DbObject (class); INT; has(); getInt(). Home: has(), getInt(), INT;
  the class keeps a clause. dup
- A-10. At most 32,767 fields. Before: DbObject (class); getFieldCount() (0 to 32,767);
  Builder (a 32,768th field refused). Home: DbObject (class); the others are the
  method's return and the Builder's refusal.
- A-11. At most 16 levels of objects and arrays, top level 1, a scalar no level. Before:
  DbObject (class); DbObject.Builder (class); Builder.build() (@throws); toDbObject()
  (@throws); DbArray.Builder.build() (15 levels below an array); package "Objects".
  Home: DbObject (class). Elsewhere: build() and toDbObject() @throws. dup (the Builder
  class's restatement of build()'s refusal removed)
- A-12. Stored bytes at most 2^31 - 1 by the format; in Java at most 2^31 - 9. Before:
  DbObject (class); DbObject.Builder (class); Builder.build() (@throws); toDbObject()
  (@throws); package "Objects" ("DbObject alone takes up to 2^31 - 9"). Home: DbObject
  (class). Elsewhere: build() and toDbObject() @throws. dup (the Builder class's
  restatement removed)
- A-13. No value is null: a field without a value is absent, an array has no absent
  element. Before: DbObject (class, "No null"); DbValue (class); DbArray (class);
  DbArray.Builder.add(); DbString(), DbByteArray() (@throws, @param); package "Null and
  absent fields". Home: package "Null and absent fields". Elsewhere: DbObject (class,
  a sentence and a link), DbValue, DbArray (class), each constructor's and add()'s
  refusal. dup
- A-14. The Builders and the value classes refuse null; toDbObject() leaves a null field
  out. Before: DbObject (class, "No null"); toDbObject(); package "Null and absent
  fields" (a put leaves a null field out). Home: toDbObject() and each refusal; the
  class keeps the sentence. dup
- A-15. getBytes(): the stored bytes, the header HEADER (0x82), then the object; a new
  array each time; a change of it changes neither the object nor what a put stored.
  Before: DbObject (class, "The bytes", "Views", "Immutable"); getBytes(); HEADER.
  Home: getBytes(). Elsewhere: DbObject (class, "The bytes" and "Views and copies",
  clauses). dup (getBytes()'s account of the earlier fault removed, its citation kept)
- A-16. One object has one byte string: fields in the order of their names' unsigned
  bytes, every number in its fewest bytes; equal fields and values give equal bytes.
  Before: DbObject (class); Builder (class), build(). Home: DbObject (class, "The
  bytes"); build() and the Builder say how they write it.
- A-17. The value classes do not override equals() and hashCode(): compare getBytes() with
  Arrays.equals(), hash it with Arrays.hashCode(). Before: DbObject (class); DbValue
  toString(). Home: DbObject (class, "The bytes"). Elsewhere: DbValue.toString() (a
  link). dup
- A-18. toString() gives a short tag, "o" for an object, not the fields. Before: DbObject
  (class, with 020-24-05, U5-10); DbValue.toString() (with U5-10). Home:
  DbValue.toString(). Elsewhere: DbObject (class, a clause, citation dropped). dup
- A-19. new DbObject(bytes) checks every rule of the format, refuses other bytes with
  BadFormatException (message starts with the condition's code, "format-1" for format
  1), copies the bytes; IllegalArgumentException for null. Before: DbObject (class);
  the constructor. Home: the constructor. dup (removed from the class)
- A-20. No UTF-8 string starts with 0x82, so a String value is never taken for an object.
  Before and home: DbObject (class).
- A-21. A lookup is a binary search on the table of fields, logarithmic, no parse.
  Before and home: DbObject (class).
- A-22. The typed getters give the value if the field is there and of their type, else
  false, 0, 0.0 or null; never a throw for the data (020-04, Q6; 020-09). Before:
  DbObject (class); each getter. Home: DbObject (class); each getter keeps its own
  default value.
- A-23. has(name, type) and getType(name) tell absent from another type. Before: DbObject
  (class); has(). Home: has(); the class keeps the clause.
- A-24. A name that no field can have (empty, over 255 bytes, a lone surrogate) is absent;
  a null name: IllegalArgumentException. Before: DbObject (class); each getter's
  @throws (null). Home: DbObject (class); each getter's @throws.
- A-25. The String[] getters follow a path of nested objects, one name per level; a part
  absent or not an object makes the field absent; null, empty or a null part:
  IllegalArgumentException, checked first. Before: DbObject (class); has(String[]),
  getInt(String[]), getLong(String[]), getDouble(String[]), getString(String[]). Home:
  DbObject (class) for the path, each method's @throws for the refusal.
- A-26. getObject() gives a view, no copy; the view's getBytes() gives its own stored
  bytes with the header. Before: DbObject (class, "Views"); getObject(); getDbValue().
  Home: DbObject (class, "Views and copies"); the methods keep their clause.
- A-27. The other getters give copies: getByteArray()'s array is the caller's; a DbArray
  holds its own bytes. Before: DbObject (class, "Views"); getByteArray(); getDbValue().
  Home: DbObject (class, "Views and copies").
- A-28. Values are immutable and may be read by any number of threads without
  synchronization. Before: DbObject (class, "Immutable and thread-safe"); DbValue
  (class); DbArray (class); DbString, DbLong, DbDouble, DbBoolean, DbByteArray (class,
  "Immutable."). Home: DbValue (class). Elsewhere: DbObject (class, a sentence with
  "(DbValue)"), DbArray ("Immutable (DbValue)"), the others "Immutable.". dup
- A-29. No class outside this package extends DbValue: its constructor is not public, and
  BergDB's jars seal the package (build.sh: Sealed: true). Before: DbObject (class,
  "outside BergDB"); DbValue (class, "outside this package"). Home: DbValue (class).
  dup, worded differently: see F-A-1.
- A-30. The Builders are not thread-safe: use one from one thread. Before: DbObject
  (class); DbObject.Builder; DbArray (class); DbArray.Builder. Home: each Builder's
  comment. dup (removed from the class comments)
- A-31. Strings: a string and a field's name are well-formed UTF-8; toDbObject(), the
  Builder and DbString refuse a lone surrogate with IllegalArgumentException; a char[]
  field keeps any chars (as an array of integers), a byte[] field any bytes. Before:
  DbObject (class, "Strings", with the definition of a lone surrogate); DbString (class,
  constructor, with the definition); toDbObject() (@throws); package "Strings". Home:
  package "Strings" (the rule, the definition, char[] and byte[]). Elsewhere: DbObject
  (class, "Strings", which calls refuse it, and "as an array of integers"), DbString
  (class, constructor @throws: a link), toDbObject() @throws. dup (the definition of a
  lone surrogate removed from DbObject and DbString's constructor)
- A-32. toDbObject()'s message names the class or the place: the field and an array
  element's index ("inner.names[3]"). Before: DbObject (class, "Strings"); toDbObject()
  (@throws). Home: toDbObject() (@throws). dup (removed from the class)
- A-33. toDbObject(): exact; public, non-static, non-transient fields by declared type; a
  null field left out; an array at the top in "array", a primitive, a wrapper or a String
  in "p"; a DbObject returned as it is; a byte[] refused; the refusals (null, not a Data
  Object, a null array element, a value of another class than its field's type, a lone
  surrogate, a cycle, over 16 levels, over 2^31 - 9 bytes). Before: toDbObject(); DbObject
  (class, "Data Objects"); package "Objects" (a put's rules). Home: toDbObject() for this
  method, package "Objects" for a put. Elsewhere: DbObject (class, a sentence and a
  link). dup
- A-34. toJavaObject(): best effort, as a get; a field of the class not stored keeps the
  constructor's value; a primitive, a wrapper or String reads "p", an array class
  "array", byte[] too as an array of integers; null if absent; ObjectCreationException
  for a class that is not a Data Object or a constructor that throws. Before:
  toJavaObject() (with the conversion rules: nearest value, a double into an integer cut
  toward zero then clamped, 12.7 is 12, the type's zero); package "Objects" (the same
  conversion rules). Home: package "Objects" for the conversions; toJavaObject() for the
  rest. dup (the conversion rules removed from toJavaObject(), a link instead)
- A-35. getFieldCount(): 0 to 32,767. Before and home: getFieldCount().
- A-36. getType(): the type char, or 'z'; LONG for every integer. Before and home:
  getType().
- A-37. getDbValue(): the value as a DbValue of its type, null if absent; a DbObject is a
  view, the others copies. Before and home: getDbValue().
- A-38. getDouble(): an integer field is not a double; getLong() reads it. Before and
  home: getDouble().
- A-39. getByteSize() of a DbObject: its encoding as a value, without the header, as it
  is nested in another object; write() writes it. Before and home: DbObject.getByteSize(),
  write().
- A-40. DbObject.Builder: fields in any order, build() sorts them; a field of a name added
  before replaces it; the builder may build again; each add refuses a bad name, a null
  value, a 32,768th field. Before and home: DbObject.Builder.
- A-41. addInt(): stored as an integer, 'l', the one integer type. Before and home:
  addInt().
- A-42. addString(): not null, no lone surrogate. Before and home: addString().
- A-43. addObject(): the nested object's bytes are copied in at build(). Before and home:
  addObject().
- A-44. build(): fields sorted by their names' unsigned bytes, format 2, nested values
  copied in; IllegalArgumentException over 16 levels or over 2^31 - 9 bytes. Before:
  build(); DbObject.Builder (class, the refusal). Home: build(). dup

### DbValue

- A-45. A DbValue is a field's value or an array's element, one of seven final classes;
  getType() gives its type char; no value is null (020-02, section 4.1). Before and home:
  DbValue (class); the type list links to DbObject's model (A-7).
- A-46. Each class gives its own value (toBoolean(), toLong(), toDouble(),
  toStringValue(), getByteArray(); DbArray its elements, DbObject its fields). Before
  and home: DbValue (class).
- A-47. getType(): one of DbObject's BOOLEAN to OBJECT. Before: DbValue (class);
  getType(). Home: getType(). dup (the class keeps "its type char")
- A-48. getByteSize() and write(): the encoding in the format, the type byte included;
  write() returns offset + getByteSize(); IndexOutOfBoundsException if 'b' is too short.
  Before: DbValue (class); getByteSize(); write(). Home: the methods. dup (removed from
  the class)
- A-49. toString(): a short tag, not the value in full ("o", "a:2", "b:" and the length,
  "d:" and the number, the value for a boolean, an integer, a string). Before and home:
  DbValue.toString() (020-24-05, U5-10).

### DbArray

- A-50. A DbArray: a list of elements, each of any of the seven types, independent; type
  char 'a'; zero length allowed; never null, no element null (020-04, section 2.1); bytes
  0x42, the elements, 0x43. Before and home: DbArray (class); the type table now
  DbObject's (A-7).
- A-51. toIntArray(), toLongArray(), toDoubleArray(): a new array, each element converted
  as a get converts into that field type, best effort (020-09, section 5.4). Before and
  home: the methods.
- A-52. iterator(): elements in order, each a new DbValue; a DbObject element a view on
  the array's bytes; no remove(). Before and home: iterator().
- A-53. DbArray.Builder: elements added in order; not thread-safe. Before and home:
  DbArray.Builder.
- A-54. add(): IllegalArgumentException for null (an array has no absent element) and for
  an array too large for a stored value (020-07, R15), checked before anything is
  allocated. Before: add() (with "BergDB stores no null (020-04, section 2.1)"). Home:
  add(); the citation is the class's. dup
- A-55. build(): IllegalArgumentException over 15 levels (an array is at level 2 or
  below; none above 16). Before and home: build().

### DbString, DbByteArray, DbLong, DbDouble, DbBoolean

- A-56. DbString: type char 's'; immutable; well-formed UTF-8 (RFC 3629); a lone surrogate
  refused (021-04). Before and home: DbString (class), with a link to package "Strings".
- A-57. DbString(): IllegalArgumentException if null (BergDB stores no null, the field
  left out; 020-04), if a lone surrogate, if its UTF-8 is too long for a stored value
  (020-07, R15). Before: the constructor, with the definition of a lone surrogate. Home:
  the constructor; the definition is package "Strings"'s. dup
- A-58. DbByteArray: any bytes up to a stored value's limit; type char 'b'; Binson's
  bytes; immutable: the constructor copies, getByteArray() gives a copy. Before and home:
  DbByteArray (class); the constructor (@param: copied, not null).
- A-59. getByteArray(): a new array; a change of it does not change the value (020-10,
  B3). Before: getByteArray(), with an account of the earlier fault. Home: getByteArray();
  the account removed, the citation kept.
- A-60. DbLong: 64 bits, the one integer type, for byte to long, stored in the fewest of
  1, 2, 4 and 8 bytes (020-07, R9; 020-02, section 4.7); 'l'; immutable. Before and home:
  DbLong (class).
- A-61. DbDouble: IEEE 754, every NaN stored as the one NaN 0x7ff8000000000000, -0.0 kept
  (020-07, R12); 'd'; immutable. Before: DbDouble (class); the constructor (the NaN).
  Home: DbDouble (class); the constructor keeps its clause.
- A-62. DbBoolean: 'n', Binson's 0x44 or 0x45; immutable. Before and home: DbBoolean
  (class).

### DataFormatException, ObjectCreationException

- A-63. DataFormatException: data in the database of an illegal format: a stored object
  that cannot be read when its index entries are updated or built (WBuilder.execute(),
  IndexBuilder); a value read as a String that is not well-formed UTF-8 (Connection.get();
  021-06); never for a value that does not fit its field: a get converts (020-09, section
  5). Before: DataFormatException (class), with a separate sentence of where it belongs.
  Home: DataFormatException (class); the throw sites in Connection, WBuilder and
  IndexBuilder keep their @throws. The where-it-belongs sentence merged into the cases.
- A-64. ObjectCreationException: the class is not a Data Object class, its constructor
  threw, or the value is not a stored object (020-09, section 5.2); for a value that is
  neither a String nor a byte[]. Before and home: ObjectCreationException (class); the
  throw sites (Connection.get(), useIndex(), usePrimary(), DbObject.toJavaObject()) keep
  their @throws.


### Found (group A)
- F-A-1. DbObject's class comment said "No class outside BergDB extends DbValue"; DbValue's
  says "No class outside this package extends DbValue". Both hold: DbValue's constructor
  is package-private (DbValue.java, `DbValue(char type)`), and build.sh seals
  `bergdb/pub/`. Not a contradiction; DbValue's narrower wording is kept as the home, and
  DbObject now points to DbValue.
- No statement of group A was found stale against the code. Checked: ObjectFormat's
  HEADER 0x82, ARRAY_START 0x42, ARRAY_END 0x43, MAX_FIELDS 32,767, MAX_LEVELS 16,
  MAX_NAME 255, MAX_STORED 2^31 - 1, MAX_ARRAY 2^31 - 9; DataObjects.toDbObject() (a
  byte[] refused, a DbObject returned as it is, an array in "array", a primitive, a
  wrapper or a String in "p"); DataObjects.toJavaObject() ("p" or "array", null if
  absent); the throw sites of DataFormatException (KvToObjectImp.entryToString(),
  IndexDefinition.entryLevels()); DbValue.toString() and the overrides; DbArray's level
  check (MAX_LEVELS - 1).


- F-A-2. DbByteArray's constructor has no @throws: its @param says "Not null" and the class
  says "up to a stored value's limit"; the code throws IllegalArgumentException for both
  (`checkValueSize`). Not added, as that would be a new statement.

### Left alone (group A)
- The per-method @param, @return and @throws of DbObject's getters and Builder, and of the
  small value classes: each states the method's own contract once; the repeated
  `@throws IllegalArgumentException If 'nameParts' is null, empty or holds a null` is one
  per method, as each method throws it.
- DbObject's table of the seven types ("The model"): the home of the format's model. The
  first paragraph of package.html's "Objects" restated the types, the NaN and -0.0, the
  name's 255 bytes and the 16 levels; settled in group D (P-6).
- Comments of private members and of the @Nano tests, and the block comments at the end
  of DbObject.java and DataFormatException.java (developer notes, not rendered).
- DbLong, DbDouble and DbBoolean: their Javadoc was short and particular already.


## Group B: DatabaseBuilder, Time, Limits, Clock and the start's exceptions

Files: DatabaseBuilder, Time, Duration, TestClock, Limits, Factory, StartupInfo
(bergdb.pub); Clock, SyncLevel, DatabaseMissingException, DatabaseNotCreatedException,
BadFormatException, LookupTimeNotAvailableException (bergdb.pub.util).

### DatabaseBuilder

- B-1. The startup distance is not the builder's: a new database has 50 MB, and
  Database.setStartupDistanceInMb() changes it, also right after the start that creates
  the database (028-13). Before: DatabaseBuilder (class); Database.setStartupDistanceInMb().
  Home: Database.setStartupDistanceInMb(). Elsewhere: DatabaseBuilder (class), a clause and
  a {@link}. [dup]
- B-2. create() opens the database in the directory, or creates one there if the directory
  holds none, as NIO's CREATE; the stream is stored in files in the directory. Before:
  create(); overview ("create() opens the database ..."). Home: create(). Elsewhere:
  overview (summary). [dup]
- B-3. create() and open() only record the directory: a builder not started holds nothing;
  start() opens the directory, for create() makes it with its missing parents, and throws
  what opening it throws (005-66). Before: create(), open(). Home: create(). Elsewhere:
  open(), a clause. [dup]
- B-4. A directory that holds a database has created.txt, written once the creation is
  durable. Before: create(); DatabaseMissingException (twice, once as "once its first
  bytes are durable"); DatabaseNotCreatedException; start() @throws DatabaseMissingException.
  Home: create(). Elsewhere: DatabaseMissingException, DatabaseNotCreatedException
  (clauses). [dup] [Found: see F-B-1]
- B-5. A directory with neither created.txt nor a stream file with a byte (missing, empty,
  other files only; so a wrong path or a volume not mounted) gets a new, empty database.
  Before: create(), twice. Home: create(). [dup]
- B-6. A directory with created.txt and no stream file with a byte is refused with a
  DatabaseMissingException; the start opened, created and wrote nothing (015-01). Before:
  create(), open(), start() @throws, DatabaseMissingException. Home:
  DatabaseMissingException (first case). Elsewhere: create(), open(), start() @throws,
  clauses. [dup]
- B-7. A directory with stream files and without created.txt is opened, and the start
  writes created.txt again (U8-8), as it writes one that names no database ID (028-88).
  Before: create(). Home: create().
- B-8. An application that must never create a database uses open(); so does a tool that
  reads one. Before: create(), open(). Home: open(). Elsewhere: create(), a clause. [dup]
- B-9. open() never creates: start() throws a DatabaseMissingException if the directory is
  missing, is not a directory, or holds no stream file with a byte, and creates and writes
  nothing then (no directory, lock file, created.txt or stream file) (015-05). Before:
  open(), start() @throws, DatabaseMissingException. Home: open(); the exception's third
  case in DatabaseMissingException. Elsewhere: start() @throws, a clause. [dup]
- B-10. A start needs write access to the directory, also one that only reads: it makes
  bergdb.lock, opens it for writing, opens the last stream file for appends; a read-only
  medium, directory or files are refused with a StreamIoException naming the file; copy
  the files to a writable directory (UB-5, 028-82). Before: open() (in full), start() (a
  sentence). Home: start(), "Write access" (moved from open()). Elsewhere: open(), a
  clause. [dup]
- B-11. memory(): the database's stream is in memory; suitable for testing. Before:
  memory(); package.html ("A first program"). Home: memory(). [Found: see F-B-2]
- B-12. clock(): a non-default clock, with a TestClock for deterministic tests; it must be
  thread-safe; IllegalArgumentException if null (019-44). Before: clock(), Clock (class),
  TestClock (class). Home: Clock (class) for thread-safety; clock() keeps its clause.
  [dup] (left: one clause each)
- B-13. cacheSizeInMb(): the budget of the cache, clamped to 4 to 100,000. Before:
  cacheSizeInMb(), Database.setCacheSizeInMb(). Home: cacheSizeInMb(). Elsewhere:
  Database.setCacheSizeInMb() (a clause, D-54). [dup]
- B-14. A small budget leaves memory to the application, a larger one likely improves
  performance; the actual cache size depends on the application, the OS and the JVM.
  Before: cacheSizeInMb(). Home: cacheSizeInMb().
- B-15. Over the budget the database evicts the index nodes and values used least
  recently, down to three quarters of the budget. Before: cacheSizeInMb(). Home:
  cacheSizeInMb(). [Found: see F-B-3]
- B-16. The default budget is a fifth of the JVM's maximum heap, clamped, or 100 with no
  maximum (020-25, C3). Before: cacheSizeInMb(), Database.setCacheSizeInMb(), package.html
  ("Good to know"). Home: cacheSizeInMb(). [dup]
- B-17. Database.setCacheSizeInMb() changes the budget while the database runs, for that
  run (005-52). Before: cacheSizeInMb(), Database.setCacheSizeInMb(). Home:
  Database.setCacheSizeInMb(). Elsewhere: cacheSizeInMb(), a clause and a {@link}. [dup]
- B-18. What the database must keep (the nodes changed since its startup position) is
  never evicted, may exceed the budget, and follows the startup distance: about 2 to 3
  times it of heap. Before: cacheSizeInMb() (twice: "of the order of the startup distance"
  and "about 2 to 3 times"), Database.setCacheSizeInMb(), Database.setStartupDistanceInMb().
  Home: Database.setStartupDistanceInMb() (the figure); cacheSizeInMb() (never evicted).
  Elsewhere: cacheSizeInMb(), the figure with a {@link}. [dup; the two wordings in
  cacheSizeInMb() merged]
- B-19. A budget below what must be kept slows the database, by design: a batch of
  eviction at each commit, a read that loads waits for the eviction thread, at most 2 ms a
  load; reads go at the pace of eviction while anything is written. Before:
  cacheSizeInMb(); Database.setCacheSizeInMb() (a clause). Home: cacheSizeInMb().
- B-20. Measured: 2 million objects at startup distance 50, budget 4 MB: heap 110 to 160 MB
  after a start, gets several times fewer than at 200 MB while a writer wrote (U4-1, U4-2).
  Before: cacheSizeInMb(); Database.setStartupDistanceInMb() (the heap figures). Home:
  cacheSizeInMb() (the gets); Database.setStartupDistanceInMb() (the heap). [dup; the
  heap figure now only at its home, see the end]
- B-21. Advice: a budget well above what must be kept; for a small heap a small startup
  distance, not a small budget. Before: cacheSizeInMb(), Database.setStartupDistanceInMb().
  Home: cacheSizeInMb() for the budget; Database.setStartupDistanceInMb() for the small
  heap (D-50). [dup]
- B-22. start(): when it returns, connections can be made. Home: start().
- B-23. A start that throws has closed its files and threads when the exception leaves;
  the start can be tried again, or the directory removed, at once (005-32). Home: start().
- B-24. One database at a time has a directory: a start while another database has it
  open, in this or another process, also one this builder started or one closing after
  stop(), throws a StreamIoException caused by a DirectoryInUseException; nothing read or
  changed; the other runs on (005-63, 015-56). Before: start() (paragraph and @throws),
  Database (class), Database.stop(). Home: start(). Elsewhere: start() @throws, Database
  (class, "The directory", a clause, D-1); Database.stop() no longer. [dup]
- B-25. The lock is the OS's lock on bergdb.lock, released when the process ends, also at
  a crash; never stale; the file need never be removed. Home: start().
- B-26. Do not delete bergdb.lock while a database has the directory: another process
  then starts, and two databases write the same stream files (U8-9). Home: start().
- B-27. In this process a start is refused at the path of a database that has not closed,
  also after its directory was deleted, moved or replaced; the start made the directory if
  missing and nothing else (021-20). Before: start(), Database.stop(). Home: start().
  [dup]
- B-28. One database at a time has the stream of memory(): IllegalStateException while the
  database started on it has not closed; memory() again for a new database; on a closed
  stream a start reads the data and its first write fails it (015-65). Before: start()
  (paragraph and @throws). Home: start(). Elsewhere: @throws IllegalStateException
  ("above"). [dup]
- B-29. A start may write: it completes a cut tail and writes created.txt if missing, after
  its last check; a start refused by a check writes nothing to the stream or created.txt
  (028-70). Durability text. Home: start(), wording kept.
- B-30. On a full disk a start may be refused with a StreamIoException, or work, and the
  database fails at its first write that needs room (U8-2). Before: start(), Database
  (class, the full disk). Home: start() for the start; Database (class) for the full
  disk. Durability text, wording kept. [dup, partly]
- B-31. A database that an earlier release encrypted is refused, with nothing opened,
  created or written: a VersioningStreamException by created.txt, else a
  StreamFormatException naming the case; the data is moved with the earlier release
  (020-28). Before: start() (paragraph and @throws), package.html "Encryption". Home:
  start(); package.html "Encryption" for the removal itself. [dup]
- B-32. @throws IllegalStateException: no create(), open() or memory(); or the memory()
  stream's database has not closed. Home: start().
- B-33. @throws DbException: StreamIoException if the directory cannot be opened or
  listed, or another database has it. Home: start().
- B-34. A storage failure during the start throws the storage's StreamIoException, or a
  StreamFormatException for a damaged stream (U8-2). Home: start().
- B-35. A StreamIoException for a file before a gap that is not the database's, and for
  the files of two databases (created.txt's ID); deleted and written nothing (028-66,
  028-81). Before: start() @throws, Database (class, "The files"). Home: Database "The
  files". Elsewhere: start() @throws, a clause (unchanged). [dup]
- B-36. A StreamFormatException if the stream is not a BergDB stream or is damaged at the
  magic bytes of its last meta block; the message names the causes; nothing written.
  Home: start().
- B-37. A database with an index of 2026.3 and before does not start
  (VersioningStreamException); it is made again from its data (020-08). Before: start()
  @throws, package.html "Objects". Home: package.html "Objects". Elsewhere: start()
  @throws (the exception's type). [dup]
- B-38. A database of a release before 2026.6 (meta blocks of version 154) is refused with
  a VersioningStreamException naming 2026.5; no file changed; the data is moved with the
  release that wrote it (028-15, 028-30). Before: start() @throws, package.html "Objects".
  Home: start(). [dup]
- B-39. A database of 2026.6 (meta 155, records of format 8) is refused naming 2026.6; no
  upgrade path; 2026.6 still opens it (031-06, A3). Home: start().
- B-40. @throws DatabaseNotCreatedException: the creation did not complete; nothing
  written; the way out. Before: start() @throws (in full), DatabaseNotCreatedException.
  Home: DatabaseNotCreatedException. Elsewhere: start() @throws, the condition and a
  reference. [dup]
- B-41. @throws DatabaseMissingException, its three cases. Before: start() @throws (in
  full), create(), open(), DatabaseMissingException. Home: DatabaseMissingException.
  Elsewhere: start() @throws, the conditions and a reference. [dup]

### DatabaseMissingException

- B-42. Second case: created.txt and a stream with no data (zeros or a part of a creation):
  the database was created; written and deleted nothing; keep the files and restore from a
  backup (028-88). Before: DatabaseMissingException, start() @throws. Home:
  DatabaseMissingException. [dup]
- B-43. The way out of the first case: restore the *.bergdb files; or, for a new database,
  remove created.txt and the empty *.bergdb files. Before: DatabaseMissingException (a
  paragraph after all three cases), start() @throws (for the first case). Home:
  DatabaseMissingException, first case (moved there, as start() had it). [dup]
- B-44. Until 028-88 such a stream gave a DatabaseNotCreatedException. Home:
  DatabaseMissingException (recovery text, kept).
- B-45. Third case: open() on a missing directory, not a directory, or no stream byte;
  nothing created or written; create() creates one there. Before: DatabaseMissingException,
  open(), start() @throws. Home: DatabaseMissingException. [dup]

### DatabaseNotCreatedException (unchanged)

- B-46. The creation did not complete: a crash left a part of what a creation writes (its
  first meta block and two records) and no committed transaction, or zeros in place of
  the first write (028-80); no data; nothing written. Home: DatabaseNotCreatedException.
- B-47. With the Pub API a returned start made its creation durable; with the Core API the
  creation is durable at the first sync, so a Core user calls Db.sync(ORDINARY) after
  Db.start() (028-40). Home: DatabaseNotCreatedException.
- B-48. Way out: remove the stream's files and created.txt and start again; never given
  for a stream with a committed transaction or a directory with created.txt. Before:
  DatabaseNotCreatedException, start() @throws. Home: DatabaseNotCreatedException. [dup]

### Clock

- B-49. A clock implementation must be thread-safe: the database's threads call getTime()
  (019-44). Before: Clock, DatabaseBuilder.clock(), TestClock. Home: Clock. [dup] (left)
- B-50. UNITS_PER_SEC: 10,000,000 clock units a second. Home: Clock.
- B-51. getTime(): 100 ns units since Unix Epoch, leap seconds not counted, a day
  24*60*60 s. Before: Clock.getTime(), Time (class), Time.resolve(). Home: Time (class);
  Clock.getTime() keeps it as the implementer's contract. [dup] (left)
- B-52. The valid range is 0 to 2^56-1; a transaction that begins outside it is refused
  with a DbException, nothing written, the database goes on; a creating start throws; a
  start of an existing database does not read the clock (020-23). Home: Clock.getTime().
- B-53. A transaction may take any time up to 2^56-1 and is refused when none is left; a
  creation takes two times (005-18, 015-55, 020-25). Home: Clock.getTime(). The history
  "until 031-06 the last 1024 units were kept ..." removed.
- B-54. The clock may go back: a transaction's time is the clock's or the next unit after
  the last transaction's time or the last currentTime(), so the times are unique and
  increasing. Before: Clock.getTime(), Transaction.getTime() ("unique"),
  Connection.setEnableKeyReplace() ("unique ... strictly increasing"). Home:
  Clock.getTime() (the mechanism). [dup]
- B-55. currentTime() gives the clock's time or the last it gave or the last transaction's,
  never decreasing; a currentTime() while the clock is out of range does not keep the
  transactions refused (020-23, 021-26). Before: Clock.getTime(); the promises in
  Database.currentTime(), Connection.currentTime(). Home: Clock.getTime() (the mechanism);
  Database.currentTime() (the promise).

### Time

- B-56. A Time: clock units of 100 ns since Unix Epoch; leap seconds not counted; valid 0
  to 2^56-1 (2198-05-04 23:50:03.7927935 UTC); immutable; any thread. Before: Time
  (class), Time.MAX, Clock.getTime(). Home: Time (class).
- B-57. Time.MAX: the largest Time, 2198-05-04 23:50:03.7927935 UTC. Home: Time.MAX.
- B-58. units(long), millis(long): IllegalArgumentException outside Time's range (005-21).
  Home: each method.
- B-59. utc(), resolve(TimeZone, String): an absolute time only; BadFormatException for a
  bad string, a field out of range, a time out of range; IllegalArgumentException for a
  null. Home: each method (unchanged).
- B-60. resolve(TimeZone, Time, String): the format (its pre block). Home: resolve().
- B-61. The format loosely follows ISO 8601; Gregorian calendar; leap seconds never
  considered; a day 24*3600 s, an hour 3600, a minute 60. Before: resolve(), Time
  (class). Home: resolve() (merged into one sentence).
- B-62. The parse is strict: no roll-over; fractions and minus times rounded to 100 ns,
  half up (020-21, 1). Home: resolve().
- B-63. A local time that summer time skips or repeats is taken as standard time (U1-9).
  Home: resolve().
- B-64. add(): IllegalArgumentException outside the range or for a null; isBetween(): t0
  <= t <= t1, IllegalArgumentException for a null; units(); toUtcString()'s format. Home:
  each method (unchanged).

### Duration, TestClock (unchanged)

- B-65. A Duration is immutable, non-negative, of 100 ns resolution; MAX is Long.MAX_VALUE
  units, about 29,000 years; seconds() rounds to the nearest unit, a value above MAX gives
  MAX, NaN and a negative are refused; units() refuses a negative. Home: Duration.
- B-66. TestClock: deterministic and thread-safe; 0 until setTime(); setTime() takes a time
  at or after the current one, else IllegalArgumentException with the time unchanged.
  Home: TestClock.

### Limits

- B-67. The limits are the same for every database, a call over one throws, writes nothing,
  and the database goes on; constants, not settings; a later release may raise them, never
  lower them. Before: Limits (class), package.html "Limits". Home: package.html "Limits";
  Limits (class) keeps its summary. [dup] (left)
- B-68. A refused put() or delete() spoils a WBuilder; an rw() action that catches a
  refusal and returns commits its other writes; so check a key first. Before: Limits
  (class), WBuilder, RwEnvironment ("Refused calls"), package.html ("Several writes at
  once"). Home: WBuilder and RwEnvironment (group C). Elsewhere: Limits (class), a clause.
  [dup] (left)
- B-69. keyBytes() and checkKey() depend on the key alone and run the check of every put
  and delete; they check the key's form and length only. Home: Limits (class).
- B-70. get() and exists() do not refuse a key over L2: they find no value. Home: Limits
  (class).
- B-71. How an index entry's levels are counted (L6): long and double 8 bytes; a string
  its UTF-8 and a byte, U+0000 and U+0001 a byte more; bytes their bytes and a byte, 0x00
  and 0x01 a byte more; at most 111 for each index of the directory; a put over it refused
  at the commit with IllegalArgumentException. Before: Limits (class), package.html
  "Limits", MAX_LEVEL_BYTES. Home: package.html "Limits" (with the advice of a hash or a
  prefix, and no entry in an index built later, both removed from Limits); Limits (class)
  keeps the count, as MAX_LEVEL_BYTES refers to it. [dup]
- B-72. A transaction (L1, L3, L5) is checked at its commit, after the index entries are
  added: up to 1 + 2k operations an object. Before: Limits (class), MAX_OPERATIONS,
  package.html "Limits". Home: package.html "Limits". Elsewhere: Limits (class), a clause.
  [dup] (left)
- B-73. The constants are the Core's, compile-time: compiled code keeps its release's
  numbers, which is safe. Home: Limits (class).
- B-74. L1 to L6, one each: MAX_OPERATIONS 500, MAX_KEY_BYTES 111, MAX_TRANS_KEY_BYTES
  56 KiB, MAX_VALUE_BYTES 8 MiB, MAX_TRANS_BYTES 32 MiB, MAX_LEVEL_BYTES 111, each with its
  refusal. Before: each constant, package.html "Limits". Home: package.html "Limits";
  each constant keeps its one-line meaning. [dup] (left)
- B-75. keyBytes(): the count per character, also over the limit; "${transactionTime}"
  counts as written; IllegalArgumentException for a null or a bad form. checkKey():
  throws what a put or a delete throws for the key. Home: each method.

### StartupInfo, Factory, SyncLevel, BadFormatException, LookupTimeNotAvailableException (unchanged)

- B-76. getStartupDuration(): the seconds of the database's own start, the recovery; less
  than start() takes. Home: StartupInfo.
- B-77. Factory.database() gives a new builder. Home: Factory.
- B-78. SyncLevel: the rule a sync waits for; no level for a replica. NONE does nothing;
  ORDINARY: on the main storage, with a file storage forced to the device. Durability
  text. Before: SyncLevel.ORDINARY, Database.stop() ("forced to the device"),
  Database.close(). Home: SyncLevel.ORDINARY. [dup] (left: durability text)
- B-79. BadFormatException: data not of its format. Home: BadFormatException.
- B-80. LookupTimeNotAvailableException: a read needs data that reclaim removed, or
  transactionInfo()'s transaction is no longer available; the read is refused, the
  database goes on. Before: the class, Database.getFirstAvailableLookupTime(),
  Connection.get()/exists()/transactionInfo()/rw() @throws. Home:
  Database.getFirstAvailableLookupTime(); the class keeps its summary. [dup] (left)


### Found (group B)
- F-B-1. When created.txt is written. DatabaseMissingException's class comment said "which
  a creation writes once its first bytes are durable"; DatabaseBuilder.create(),
  DatabaseNotCreatedException and DatabaseMissingException's own second case say "once
  the creation is durable". The code supports the latter: Db.start() syncs the creation's
  two records (syncCreation(creationEnd), 028-18) and only then calls writeCreatedTxt().
  DatabaseMissingException now says "once it is durable (DatabaseBuilder.create())".
- F-B-2. memory()'s data after a close. package.html ("A first program") says "memory()
  gives a database in memory, gone when it closes"; DatabaseBuilder.start() says that once
  the database on memory()'s stream has closed, a start of the same builder starts a
  database on the closed stream that reads the data (its first write fails it). The code
  supports start()'s text: DatabaseBuilderImp.refuseStreamInUse() refuses only while that
  database has not closed. Not changed (F-D-2).
- F-B-3. "Evicts those used least recently" (DatabaseBuilder.cacheSizeInMb()): the eviction
  is CLOCK (Eviction.sweep(): a handle used since the hand last passed gets a second
  chance), an approximation of least recently used, not an exact order. Kept as it is.


### Left alone (group B)
- Time's private @Nano test methods: their comments are Javadoc in form (about 60 lines
  the counter counts) but not API and not rendered; they record what each test checks.
- Time's format definition (the pre block of resolve()), Duration, TestClock, Factory,
  StartupInfo, BadFormatException: short, each statement stated once.
- SyncLevel and DatabaseNotCreatedException: durability and recovery text, no exact
  repetition inside them; DatabaseNotCreatedException is the home that start() now refers
  to.
- LookupTimeNotAvailableException: a two-sentence summary of when it is thrown; its home is
  Database.getFirstAvailableLookupTime() (D-58).
- Limits' constants: each keeps its one-line meaning, though package.html states the same.
- The start() text on what a start writes, a full disk, and the version refusals: kept word
  for word (durability text and refusals), only the repetition of DatabaseMissingException
  and DatabaseNotCreatedException in its @throws reduced to the conditions and a reference.
- Code comments (Factory's note on pubimp, Clock's time-unit discussion): not Javadoc.

### Done in group D's files
- B-24 and B-27 (one database at a time; a start at the path of a database not closed):
  Database's class comment ("The directory") now says them in a clause with a link to
  DatabaseBuilder.start(); stop()'s two paragraphs on it are gone (D-1).
- B-13, B-16, B-18 (the budget's range, default, what must be kept):
  Database.setCacheSizeInMb() now says them in clauses with a link to cacheSizeInMb()
  (D-54, D-56, D-57).
- B-20 and B-21 (the catalogue's heap figures and the advice): their home is
  Database.setStartupDistanceInMb() (D-50); cacheSizeInMb() keeps its own U4-1 figure
  and the advice as a clause with a link, and no longer repeats the heap of 110 to 160 MB.


## Group C: indexes, builders, Action, Transaction, exceptions

### WBuilder

- C-1. A WBuilder builds one write-only transaction: get it with Connection.w(), add puts and
  deletes, execute() once. Before: WBuilder (class); Connection.w(). Home: WBuilder (class).
- C-2. Of several puts and deletes of one key in a transaction, the last one counts (bergdb
  015-40, 020-25). Before: WBuilder (class); RwEnvironment (class, for an action). Home:
  WBuilder (class) for w(); RwEnvironment (class) for rw(), each for its own type.
- C-3. A refused put() or delete() adds nothing and spoils the builder: execute() and every
  later put()/delete() throw IllegalStateException, nothing written, also when the refusal
  was caught; the message names the first refused call, its exception the cause (bergdb
  024-26, U26-5). Before: WBuilder (class), put() and delete() @throws, execute() @throws;
  package.html "Several writes at once" and "Limits". Home: WBuilder (class). Elsewhere:
  WBuilder.put(), delete(), execute() @throws (a clause, "the class comment"); package.html
  (a clause, the parent's file). dup
- C-4. Until release 2026.5 a caller that caught the refusal and called execute() committed
  the other puts. Before: WBuilder (class). Removed: history; the release notes of 2026.5
  ("A refused put or delete spoils its builder") record it.
- C-5. A key made by the program is checked before the call with Limits.checkKey() or
  Limits.keyBytes() (bergdb 026-02). Before: WBuilder (class); RwEnvironment (class);
  Connection (class, "Keys"); package.html "Limits"; Limits. Home: package.html "Limits" and
  Limits (group B). Elsewhere: WBuilder (class), RwEnvironment (class): a clause with the
  links. dup
- C-6. execute() spends the builder, also when it throws, except for the IllegalStateException
  of a connection that another thread is in a call of, which leaves it unspent; a spent
  builder's put(), delete(), execute() throw IllegalStateException (bergdb 020-21, 2;
  021-22). Before: WBuilder (class, twice: "execute() spends" and "Threads"), execute()
  (body and @throws). Home: WBuilder.execute(). Elsewhere: class (a clause). dup
- C-7. A builder is for one thread; one that threads share takes their calls one at a time;
  a put()/delete() after execute(), also one that waited for it, throws
  IllegalStateException (bergdb 021-22). Before: WBuilder (class); Connection (class,
  "Threads", a clause). Home: WBuilder (class).
- C-8. delete() adds a delete; no effect if the key has no entry; IllegalArgumentException
  for a null, invalid or over-111-byte key (L2), the builder spoiled; IllegalStateException
  if spent or spoiled. Before: WBuilder.delete(). Home: WBuilder.delete().
- C-9. put(): a String stored as its UTF-8 bytes, a byte[] as it is; a byte[] is copied at
  the put. Before: WBuilder.put(); Connection.put() @param; RwEnvironment.put(). Home:
  WBuilder.put(), Connection.put() and RwEnvironment.put() each say it of their put (one
  clause each). dup
- C-10. Every string put is stored as well-formed UTF-8; a lone surrogate is refused with
  IllegalArgumentException (bergdb 021-04, 019-44). Before: WBuilder.put() (body and
  @throws, with the definition of a lone surrogate); RwEnvironment.put(); Connection.put();
  Connection (class, "Strings"); package.html "Strings". Home: package.html "Strings".
  Elsewhere: WBuilder.put() (a clause and the @throws case, the definition dropped),
  RwEnvironment.put() (a clause). dup
- C-11. An object is put only at an object key (no suffix, or ".obj"); at another key
  IllegalArgumentException ("Bad key"). Before: WBuilder.put() (body); RwEnvironment.put();
  Connection.put() @param; package.html "Objects". Home: package.html "Objects".
  Elsewhere: WBuilder.put() (a clause, the exception moved to its @throws), RwEnvironment.put()
  (a clause). dup
- C-12. With key replace on, as the connection had it at w(), "${transactionTime}" in the
  key is replaced by the transaction's time (bergdb 020-24-02, I-6). Before: WBuilder.put();
  Connection.setEnableKeyReplace(). Home: Connection.setEnableKeyReplace(). Elsewhere:
  WBuilder.put() (one sentence: when the setting is taken). dup
- C-13. put()'s refusals with IllegalArgumentException: key (L2), null object, lone
  surrogate (field and index named), value over 8 MiB as stored, counted before copying
  (L4), an object that cannot be stored exactly (not a Data Object class, null array
  element, a value's class not its field's type, a cycle, nesting over 16); message names
  the class or place; a null field is left out; the put not added, the builder spoiled
  (bergdb 020-09, 021-23, 024-17). Before: WBuilder.put() @throws (the value limit twice:
  "a value of more than 8 MiB" and "its stored value is larger than 8 MiB"); package.html
  "Objects" and "Limits"; Connection.put() and RwEnvironment.put() ("as for WBuilder.put()").
  Home: WBuilder.put() @throws, the list of a put's refusals that Connection.put() and
  RwEnvironment.put() refer to; the rules behind them in package.html. The two 8 MiB
  clauses merged into one. dup
- C-14. execute() executes the puts and deletes as one transaction and returns it when
  committed. Before: WBuilder.execute(). Home: the same.
- C-15. execute()'s IllegalStateException: spent; another thread in a call of the connection
  (nothing run, unspent); spoiled (nothing written, the first refused call named). Before:
  WBuilder.execute() @throws. Home: the same.
- C-16. execute()'s DbException: refused as Connection.put() is (limits of a transaction,
  500 operations, 56 KiB of keys, 32 MiB; stopping or stopped), nothing written, the
  database goes on; key replace makes two keys one (bergdb 024-16), not run again; an
  interrupt while it waits to run again after a conflict, met by puts or deletes at object
  keys as they run as an rw() does (bergdb 020-10, section 5.1): not run, flag set. Before:
  WBuilder.execute() @throws; Connection.put(), rw(); Database "Interrupts". Home: the
  limits in package.html "Limits"; the interrupt in Database "Interrupts"; WBuilder.execute()
  keeps its own cases.
- C-17. execute()'s DbFailedException: the database has failed, in this transaction or
  before; it then refuses every transaction and read until restarted. Before:
  WBuilder.execute(); Connection.put(), delete(), rw() (the same words). Home: Database
  "Errors" and DbFailedException. Elsewhere: WBuilder.execute() (the condition and a link).
  dup
- C-18. execute()'s DataFormatException: a byte[] put that is an object of format 1 at an
  object key of an indexed directory; nothing written, the database goes on. Before:
  WBuilder.execute(); Connection.put(), rw(); IndexBuilder rule 1; package.html "Objects".
  Home: IndexBuilder (class, rule 1). Elsewhere: each @throws keeps the condition. dup
- C-19. execute()'s IllegalArgumentException for an object whose levels take more than 111
  bytes (L6). Before: WBuilder.execute(); Connection.put(), rw(); IndexBuilder rule 3;
  package.html "Limits". Home: package.html "Limits". Elsewhere: each @throws keeps the
  condition. dup

### RwEnvironment

- C-20. The environment of a read-write transaction: the action reads, writes and sets outputs
  through it. Before: RwEnvironment (class). Home: the same.
- C-21. The environment is valid only while Action.run() runs; it is closed when the action
  returns or throws, before the commit, for every thread; a call after that, or one that has
  not made its change by then, throws IllegalStateException and changes nothing; each run has
  an environment of its own (bergdb 021-21). Before: RwEnvironment (class, twice: its first
  paragraph and "Threads"); Action.run() (a clause). Home: RwEnvironment (class, "Threads").
  Elsewhere: Action.run() (a clause). dup
- C-22. The action may use the environment from several threads; their calls are taken one at
  a time; each read at the read time and in the read set; the action should wait for its
  threads (bergdb 021-21). Before: RwEnvironment (class); Connection (class, "Threads", a
  clause); package.html "Good to know" (a clause). Home: RwEnvironment (class, "Threads").
- C-23. The action waits on these threads only, and the work it hands them is short, as its
  own is (Connection.rw(); bergdb 010-R7). Before: RwEnvironment (class). Home: the same; the
  sentence kept as written on 2026-11-30 (UA-3, R7).
- C-24. Refused calls: a put or delete that throws IllegalArgumentException changes nothing;
  the environment is not spoiled, unlike a WBuilder; an action that catches the refusal and
  returns commits its other writes; the database keeps its index entries consistent; the
  meaning of the action's own keys is the action's responsibility (bergdb 024-27, QR1).
  Before: RwEnvironment (class), put() and delete() @throws (a clause). Home: RwEnvironment
  (class, "Refused calls").
- C-25. get(): the value as an object of 'clazz', or null; the classes as Connection.get()
  (bergdb 020-09). Before: RwEnvironment.get(); ReadInterface.get(); Connection.get(). Home:
  Connection.get(). Elsewhere: RwEnvironment.get(), ReadInterface.get() (a clause). dup
- C-26. A byte[] that a get returns is the database's own array: do not change it; a change
  changes later reads in every connection until the value leaves memory or a restart; copy
  it with clone() (bergdb 015-47). Before: RwEnvironment.get(); ReadInterface.get();
  Connection.get(); Connection.useIndex(), usePrimary() (clauses); UsePrimaryBuilder (a
  clause). Home: Connection.get() (the parent's file; it must keep the full text).
  Elsewhere: RwEnvironment.get(), ReadInterface.get(): "do not change it" and a link. dup
- C-27. The action's reads read one state, the latest as of its first read, and do not see
  the transaction's own puts and deletes (bergdb 018-04, Q1). Before: RwEnvironment.get(),
  exists(); Action.run(). Home: RwEnvironment.get(). Elsewhere: exists() (its own clause),
  Action.run() (a clause). dup
- C-28. get()'s ObjectCreationException and DataFormatException are the action's exceptions:
  an action that catches one and goes on commits what it wrote (bergdb 020-24-11, U11-7;
  021-06); IllegalArgumentException for a bad key or a null clazz (bergdb 020-25). Before:
  RwEnvironment.get(). Home: the same.
- C-29. exists(): in the state get() reads; IllegalArgumentException for a bad or null key
  (bergdb 019-05). Before: RwEnvironment.exists(). Home: the same (unchanged).
- C-30. delete(): deletes the key's entry if it exists, else nothing; IllegalArgumentException
  for a bad, null or over-111-byte key (L2); a refused call changes nothing. Before:
  RwEnvironment.delete(). Home: the same.
- C-31. put(): as WBuilder.put(); a byte[] copied at the put; strings well-formed UTF-8; an
  object only at an object key; key replace as the connection had it at rw(), the time of the
  run that commits (bergdb 020-24-02, I-6); IllegalArgumentException as for WBuilder.put();
  a refused call changes nothing. Before: RwEnvironment.put() (three paragraphs). Home: the
  rules in package.html ("Strings", "Objects"), the refusals in WBuilder.put(); the key
  replace's time of the committing run here. The object-key refusal moved from the body to
  the @throws. dup
- C-32. setOutput(): a result for the caller, read with Transaction.getOutput() after the
  commit; in memory only; cleared before a rerun, so the caller gets the committing run's;
  a name set again replaces its value; IllegalArgumentException for a null or empty name or a
  null value. Before: RwEnvironment.setOutput(); Action.run() (a clause); Connection.rw() (a
  clause). Home: RwEnvironment.setOutput() (unchanged).

### Action

- C-33. Action is the code of an rw-transaction. Before: Action (class). Home: the same
  (unchanged).
- C-34. run() may run more than once: if another transaction modifies what it read before its
  writes are applied, it runs again (software transactional memory). Before: Action.run();
  Connection.rw() (a clause); package.html "Read, then write". Home: Action.run().
- C-35. Results go through outputs, the committing run's. Before: Action.run();
  RwEnvironment.setOutput(); Connection.rw(). Home: RwEnvironment.setOutput(). Elsewhere:
  Action.run() (a clause). dup
- C-36. If run() throws a non-Error Throwable, nothing is written, rw() throws it as it is,
  the database goes on; an Error fails the database (bergdb 020-24-11, U11-7). Before:
  Action.run(); Connection.rw() (a clause); Database "Errors" (the Error). Home: Action.run();
  the Error's failure in Database "Errors".
- C-37. A call of a Connection or the Database inside run() is a transaction of its own,
  committed at once, not undone, made again at each run; one that writes what the action
  read loops until an interrupt or a stop (bergdb 020-24-11, U11-4). Before: Action.run();
  Connection.rw() (a paragraph). Home: Action.run(). Elsewhere: Connection.rw() (the
  parent's file). dup
- C-38. run() is the application's code; keep it conservative and limited; arbitrary code is
  not supported; one that runs longer than the retain duration may make rw() throw
  LookupTimeNotAvailableException (bergdb 010-R7). Before: Action.run(); Connection.rw();
  RwEnvironment (class); package.html; Database.maintain(). Home: Connection.rw() (the
  parent's file). Action.run()'s paragraph kept as written on 2026-11-30 (UA-3, R7). dup
- C-39. The environment may be used by several threads while run() runs, and is closed when
  it returns or throws. Before: Action.run(); RwEnvironment (class). Home: RwEnvironment
  (class, "Threads"). Elsewhere: Action.run() (a clause, now naming "Threads"). dup

### ReadInterface

- C-40. ReadInterface is common to RwEnvironment and Connection, for composable reads. Before:
  ReadInterface (class). Home: the same (unchanged).
- C-41. exists(): IllegalArgumentException as for get(), in a connection and an
  rw-transaction alike (bergdb 019-05); LookupTimeNotAvailableException as Connection.get()
  (bergdb 020-24-06, U6-6). Before: ReadInterface.exists(). Home: the same (unchanged).
- C-42. get(): the value as an object of 'clazz', or null; the classes; the byte[] is the
  database's own; ObjectCreationException, DataFormatException, IllegalArgumentException and
  LookupTimeNotAvailableException as Connection.get(). Before: ReadInterface.get(). Home:
  Connection.get(). Elsewhere: ReadInterface.get() (clauses; the 015-47 paragraph and the
  classes' paragraph shortened, see C-25, C-26). dup

### Transaction, TransactionInfo, Kv

- C-43. A Transaction is a transaction that was executed, w or rw; a read is none; do not
  keep references to it long, so that Connection and Database can be collected. Before:
  Transaction (class). Home: the same (unchanged).
- C-44. getOutput(): the output of the committing run, or null; null for every name of a
  w-transaction; IllegalArgumentException, ClassCastException. Before: Transaction.getOutput().
  Home: the same (unchanged).
- C-45. getTime(): the time when the transaction was executed, unique among the database's
  transactions. Before: Transaction.getTime(); Connection.setEnableKeyReplace() ("unique ...
  and strictly increasing"). Home: Transaction.getTime() (unchanged); Connection's sentence
  is the parent's.
- C-46. sync() and sync(SyncLevel) of a Transaction: wait until this transaction is durable;
  DbException if faulty or failed, interrupted (stays committed, flag set; bergdb 005-46),
  or the database stops first; IllegalArgumentException for a null level (bergdb 020-25).
  Before: Transaction.sync(), sync(SyncLevel); Database.sync(); Connection.sync(). Home:
  Database.sync(). Transaction's text is durability text: kept unchanged.
- C-47. TransactionInfo: the time and the KVs of the transaction that wrote the last value a
  get() retrieved; kvs() holds the user's puts and deletes, a delete of a key without an entry
  left out (bergdb 018-04, Q4), the index entries and keys that are no Pub API keys left out
  (bergdb 020-22), a delete as value null. Before: TransactionInfo; Connection.transactionInfo()
  (the index entries and the Core keys again). Home: TransactionInfo.kvs() (unchanged);
  Connection.transactionInfo() is the parent's.
- C-48. Kv: an immutable key-value pair. Before: Kv. Home: the same (unchanged).

### IndexBuilder

- C-49. A user index orders a directory's values by 1 to 8 levels, each a field; the call
  order dir(), type()/field() per level, start() (bergdb 020-10, section 3.1). Before:
  IndexBuilder (class). Home: the same.
- C-50. start() creates the index and starts its build; join() waits until it is active and
  throws IndexBuildException on a failed build. Before: IndexBuilder (class and start());
  Job; package.html "Indexes". Home: IndexBuilder.start(), Job.join(). Elsewhere: class (a
  clause).
- C-51. Each call is checked at once, in order; the builder is spent after start(), whatever
  it threw. Before: IndexBuilder (class). Home: the same.
- C-52. Rule 1: a key with a suffix other than ".obj", or a value that is not a stored object
  (0x82 and the full check), has no entry; a String value never is an object, a byte[] that
  passes the check is; an object of format 1 is refused: a byte[] put of it in an indexed
  directory throws DataFormatException, a build over it fails, also over a String or byte[]
  whose bytes are a whole object of format 1 (a build reads the bytes alone; a String put is
  never taken for one); a put over it and a delete of it work (bergdb 020-08, section 3).
  Before: IndexBuilder rule 1; Connection.get() (Object.class); UsePrimaryBuilder (class);
  package.html "Objects"; Connection.put(), rw(), WBuilder.execute() (@throws
  DataFormatException). Home: IndexBuilder rule 1 for the index; how a format-1 object is
  told ("bergo", the version 1, a field count, a field table that fits; a value that only
  starts so is not one; the example of "bergo" and U+0001, U+0000, U+0000): Connection.get()
  (the parent's file). Elsewhere: IndexBuilder rule 1 and UsePrimaryBuilder (a clause and a
  link). dup
- C-53. Rule 2: the levels' kinds ("long", "double" but NaN, "string", "bytes"), no kind
  converted, a boolean, an array, an object or an absent field gives no entry; a float field
  is found by eq(0.1f), not eq(0.1). Before: IndexBuilder rule 2; package.html "Objects" (the
  float, with 0.10000000149011612 and bergdb 020-24-12, U12-6). Home: rule 2 for the kinds;
  the float's storage in package.html "Objects". Elsewhere: rule 2 (a clause and a link). dup
- C-54. Rule 3: levels over 111 bytes (L6): a put is refused with IllegalArgumentException, a
  build gives a value put before no entry (bergdb 024-17, QL4). Before: IndexBuilder rule 3;
  package.html "Limits"; WBuilder.execute(), Connection.put(), rw() @throws. Home: package.html
  "Limits". Elsewhere: rule 3 (kept as a short rule with the link). The history "(4,096 bytes
  and no entry until release 2026.5)" removed: the release notes of 2026.5 record it. dup
- C-55. The order of a level; a language's order by a collation key in a "bytes" level.
  Before: IndexBuilder (class). Home: the same (unchanged).
- C-56. Every put and delete at an object key of the directory keeps the index; a String or
  byte[] over an object deletes its entry. Before: IndexBuilder (class). Home: the same.
- C-57. dir(), type(), field(), nestedField(String), nestedField(String[]): their arguments
  and exceptions. Before: each method. Home: the same (unchanged).
- C-58. start(): one transaction in state building; a background build; from its return every
  write keeps the index; join() at once for an empty directory; a stop before the end: the
  next start builds again from the first key; a crash before the creation is durable undoes
  it. Before: IndexBuilder.start(). Home: the same (durability sentence unchanged).
- C-59. When a build fails (deleted while building; a value it cannot index, the cause a
  DataFormatException; another exception, a bug) and what follows (join() throws each time,
  getStatus() FAILED, the database goes on, an index not deleted stays and is built again at
  the next start). Before: IndexBuilder.start(); Job.join(); JobStatus.FAILED;
  IndexBuildException (class); package.html "Good to know". Home: IndexBuildException (class).
  Elsewhere: IndexBuilder.start(), Job.join(), JobStatus.FAILED (a clause and a link);
  package.html is the parent's. dup (stated four times in this group). See F-C-1.
- C-60. A build is paced: steps of at most 25 values or about 1 MB, a pause of half a step's
  time, at most a second; a cache budget below what must be kept slows it; getStatus().count()
  is its progress, with no total (bergdb 020-10, section 6.1; 020-24-04, U4-3). Before:
  IndexBuilder.start(); JobStatus.count() (a clause). Home: IndexBuilder.start() (unchanged).
- C-61. start()'s exceptions: IllegalStateException, IndexAlreadyExistsException, DbException
  (nothing changed). Before: IndexBuilder.start(); IndexAlreadyExistsException. Home:
  start() (unchanged).

### Job, JobStatus, IndexBuildException

- C-62. A Job is an index's build in this process, from start() or Database.indexJob();
  join() waits and throws IndexBuildException on a failure, as Future.get(); getStatus()
  never throws. Before: Job (class); getStatus() (again). Home: Job (class) and getStatus().
  The class's "follows a build without exceptions" is getStatus()'s "never throws for a
  failed build" and its snapshot.
- C-63. getStatus(): a snapshot, immutable, its values taken at the call (bergdb 015-39);
  FAILED with the reason, no throw. Before: Job.getStatus(). Home: the same (unchanged).
- C-64. join(): ACTIVE when built, BUILDING if the database stopped or failed; at once if
  ended; an interrupt ends the wait, BUILDING, the flag set (bergdb 005-46); ACTIVE is
  committed, not durable: a crash or a failure before a sync can undo the build or the
  creation (bergdb 020-24-08, U8-10). Before: Job.join(); Database "Interrupts" (a clause).
  Home: Job.join() (unchanged; durability text).
- C-65. join() throws IndexBuildException each time after a failure, also on the job that
  indexJob() gives later. Before: Job.join(); IndexBuilder.start(); Database.indexJob(). Home:
  Job.join().
- C-66. join(int): as join(), at most millis; 0 waits as join(); IllegalArgumentException
  for a negative millis (bergdb 020-21, 3). Before: Job.join(int). Home: the same (unchanged).
- C-67. JobStatus: immutable; the states BUILDING (runs, or waits for the next start), ACTIVE
  (built, kept by every write), FAILED; count() the values read in this process, without a
  total; reason() and note(). Before: JobStatus. Home: the same; FAILED shortened (C-59).
- C-68. A deleted index is gone; for any other, the failure is kept in this process only and
  the next start builds again. Before: JobStatus.FAILED; IndexBuildException (class);
  IndexBuilder.start(). Home: IndexBuildException (class). Elsewhere: JobStatus.FAILED (one
  sentence kept, as an enum constant's reader needs it). dup
- C-69. IndexBuildException: its status FAILED and its cause; no cause for a deletion; a
  DataFormatException or InternalDataException for data it cannot index; the way out (delete
  the index, or replace or delete the values and restart); a stop is no failure; not a
  DbException. Before: IndexBuildException (class). Home: the same.

### UsePrimaryBuilder, UseIndexBuilder

- C-70. The listing's call order and checks; what it lists (the directory's own keys, in the
  names' code point order, from startAt(); keys that no String key names left out, bergdb
  021-06); per class, which values. Before: UsePrimaryBuilder (class). Home: the same
  (unchanged).
- C-71. What a listing takes as an object (a stored object at an object key; a byte[] that
  passes the check; format 1, refused by next(), left out by String.class). Before:
  UsePrimaryBuilder (class), with how format 1 is told. Home: Connection.get() for how it is
  told (C-52). Elsewhere: UsePrimaryBuilder (the listing's consequences and a link). dup
- C-72. The listing's lookup time is resolved at usePrimary(); every iterator reads at it;
  usePrimary() is a read for freezeLookupTime(); a listing does not change transactionInfo().
  Before: UsePrimaryBuilder (class); Connection.usePrimary(); Connection.useIndex() (for a
  scan). Home: UsePrimaryBuilder (class) and UseIndexBuilder (class) for their builders;
  freezeLookupTime()'s rule in Connection.freezeLookupTime(). Connection's clauses are the
  parent's. dup
- C-73. An iterator throws LookupTimeNotAvailableException when its time falls behind the
  first available lookup time, IllegalDbStateException after Database.stop() at its next read
  (bergdb 020-24-03, U3-5), and what get() throws for a value it cannot convert, going on
  after it. Before: UsePrimaryBuilder (class); UseIndexBuilder (class); Database.stop();
  Connection.useIndex(). Home: Database.stop() for the stop, Database.getFirstAvailableLookupTime()
  for the time; each builder keeps its one sentence (now with a link to Database.stop() in
  UsePrimaryBuilder). dup
- C-74. An iterator holds nothing to release, no close(); one page in memory (100 keys and
  values; 100 entries and the last value for a scan); it may be dropped (bergdb 020-24-04,
  U4-5). Before: UsePrimaryBuilder (class); UseIndexBuilder (class). Home: each builder for its
  own iterator (unchanged).
- C-75. UseIndexBuilder: the order (the levels, then the keys by their names' UTF-8 bytes,
  bergdb 020-24-02, I-8), the grammar, the checks, the result (stale entries skipped, the
  conversion as a get's), the methods. Before: UseIndexBuilder. Home: the same (unchanged).

### The exceptions

- C-76. DbException: a refusal (checked before anything changed; the database as it was) or a
  failure (the database fails; DbFailedException with the stream exception as cause; an Error
  as it is); InternalDataException for malformed internal data, the database going on; any
  DbException may be taken as a reason to restart, which is always safe (bergdb 005-01,
  005-17, 005-30, 005-31, 019-10, 020-09, 021-17). Before: DbException; Database "Errors";
  DbFailedException. Home: DbException (class) for the two kinds (unchanged); the failure's
  consequences in Database "Errors".
- C-77. DbFailedException: what fails the database; the cause (the first failure for a later
  call); the call that met an Error throws it, later calls this exception with it as cause
  (bergdb 019-10); no rollback after the checks; after a failure every transaction and read is
  refused and the application should end its process. Before: DbFailedException; Database
  "Errors". Home: Database "Errors". Elsewhere: DbFailedException (the cause and a summary,
  with the link).
- C-78. After a failure: the next start recovers as after a crash, a failed transaction there
  if its record was written; an in-memory database is lost; sync() works while the storage
  does, and stop() and close() (bergdb 005-01, 005-30). Before: DbFailedException (class);
  Database "Errors" (the same statements, compared one by one). Home: Database "Errors".
  Elsewhere: DbFailedException (a link: "what the next start recovers, and which calls still
  work"). The repetition removed; recovery text, so its place after the change is Database
  "Errors" only. dup
- C-79. A refusal leaves the database as it was: BergDB checks everything that may refuse a
  transaction before it changes anything. Before: DbFailedException; DbException ("A
  refusal"). Home: DbException (class). Removed from DbFailedException as repetition. dup
- C-80. An expired lookup time does not fail the database, nor does a read during a stop.
  Before: DbFailedException; Database "Errors" and stop(). Home: Database. Elsewhere:
  DbFailedException (kept, one sentence). dup
- C-81. IllegalDbStateException: the database not started, stopping or stopped, or failed
  (DbFailedException). Before: IllegalDbStateException. Home: the same (unchanged). See F-C-2.
- C-82. NoSuchIndexException: deleteIndex() and indexJob() now, useIndex() at its lookup
  time, also when the index is building then (bergdb 020-10, sections 3.2, 3.6);
  IndexAlreadyExistsException: start() when an index of the name exists, building or active.
  Before: the two classes; Database.deleteIndex(), indexJob(); Connection.useIndex();
  IndexBuilder.start(). Home: the methods' @throws; the classes (unchanged).
- C-83. bergdb.pub.util is part of the Pub API; it holds types that lower layers share, to
  avoid circular dependencies; it depends on nothing. Before: util/package.html. Home: the
  same (unchanged).


### Found (group C)
- F-C-1. When a build fails, in two wordings. IndexBuildException said "any other
  RuntimeException, a bug in BergDB"; JobStatus.FAILED said "an exception that is neither a
  stop of the database nor a refusal". The code supports JobStatus's: IndexBuilderImp's step
  loop and activate() end the thread on a StreamIoException or IllegalDbStateException (a
  stop; BUILDING), wait and retry on a DbException or LookupTimeNotAvailableException,
  and fail the build on a DataFormatException, an InternalDataException or any other
  RuntimeException (IndexBuilderImp.startBuild's comment says the same). The home,
  IndexBuildException, now says "any other RuntimeException, neither a stop of the database
  nor a refusal, a bug": JobStatus's words, no new statement. That an expired read is
  retried too is in no Pub Javadoc; not added.
- F-C-2. IllegalDbStateException says it is thrown "before it has been started". No Pub API
  call reaches a Database before its start (DatabaseBuilder.start() returns a started one);
  the Core's Db throws it so (Db.assertStateIsZero(), and the state check whose state is not
  ACTIVE, STOPPING or FAILED). Kept as it is: true of the Core, unreachable in the Pub API.
- F-C-3. RwEnvironment.get() declares no LookupTimeNotAvailableException, though
  ReadInterface.get(), which it overrides, does, and Connection.rw() says that a read through
  the environment after reclaim's cut throws it, as the action's exception (031-08, UA-3).
  Not added (no statement in a new place); a @throws there with a link to Connection.rw()
  would close the gap.


### Left alone (group C)
- UseIndexBuilder, Transaction, TransactionInfo, Kv, NoSuchIndexException,
  IndexAlreadyExistsException, IllegalDbStateException, DbException and util/package.html:
  each statement is made once there, or the text is durability text (Transaction.sync(),
  sync(SyncLevel)); a rewrite would change words, not length. DbException's "A failure"
  paragraph was shortened and then restored: its "a failure in a transaction fails the
  database; so does a stream error in a read or a sync" is narrower than "a failure fails
  the database", and a shorter wording risked a stronger statement.
- Job.join()'s first paragraph, IndexBuilder.start()'s first paragraph and its pacing:
  durability text or the only statement of the fact.
- Action.run()'s R7 paragraph and RwEnvironment's R7 sentence (2026-11-30): as written.
- The comments after the classes (/* Log ... */, // notes) in RwEnvironment, UsePrimaryBuilder,
  DbException and Kv: not Javadoc, history and design notes; outside the task's scope.
