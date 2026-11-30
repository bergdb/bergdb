028-95, inventory: the Core API's Javadoc, statement by statement
===================================================================

Every statement of the Javadoc in scope (028-95's readme, "The Core
API") that a caller may rely on or must obey, with the places that
stated it before the change (`main` at d5270cc8) and its home after it
(the branch `028-95-javadoc-core`). Written 2026-11-30.

Notation:

* "Db class, X" is the section X of Db's class comment; `m()` is a
  method's Javadoc; `@throws E` its Throws entry for E.
* **Home**: where the statement is stated in full after the change.
  "Unchanged" means that its text did not change.
* Marks: **dup** (stated in more than one place before), **reworded**
  (said in other words, the meaning kept), **history** (a sentence of
  how it came to be removed, its citations kept), **kept** (text that
  028-95 does not change: written from 2026-11-27 after Frans's
  decisions, or on durability), **found** (listed in the readme's
  "Found").
* A statement in a method's Throws that names one of the method's own
  exceptions stays there, as the rule of the entry wants each exception
  and when in the method's comment; where the same rule has a home
  elsewhere, the Throws entry is the clause.


A. The Core API (Db class, "The Core API")
-----------------------------------------

* **A1.** The Pub API is BergDB's stable, default and preferred API; the
  Core API is for low-level control or the most performance, less
  stable (may change faster), less safe (its writes can break the Pub
  API's data), mostly the layer the Pub API is built on. Before: Db
  class, "The Core API"; DbBuilder class, second paragraph. After: home
  Db class, unchanged; DbBuilder's paragraph unchanged (a clause with
  the citation). **dup**.
* **A2.** The list of what the Core API is (Db, DbBuilder but its test
  members, Trans.Builder, Trans's outputs tt, tpos, lastPos, nextPos,
  GetData, GetMany, Kvt, StoredTrans with getKey(), getValueNode(),
  isCopy(), StartInfo, Keys' conversions, the transformations and what
  a key transformation uses, FileStream and MemoryStream, the named
  exceptions). Before and after: Db class, unchanged. **kept**.
* **A3.** Everything else reachable is internal and may change without
  notice (Db.internal(), Internal, ExecuteData, TestHooks,
  TestNodeSize, listeners, lookupTime(), checkNodes(), members called
  internal or for tests, Trans's other fields, GetMany.Chain, the stream
  classes beyond making a stream). Before: Db class; DbBuilder class
  ("members ... for tests are internal"); lookupTime(); internal();
  Trans.Builder.putLongKey() and deleteLongKey() ("Internal, not API").
  After: home Db class, unchanged; the members' own notes unchanged.
  **dup**.
* **A4.** A Db is for a user who really needs the highest performance
  or a feature that the Pub API does not give. Before: Db class, second
  paragraph ("should not be used directly by users unless ..."), in
  other words than A1's. After: Db class, second paragraph, one
  sentence. **dup** (with A1), **reworded**.
* **A5.** The Core Data API is getOne(), getMany(), getTrans() and
  execute(): the only methods the Core Layer's consumer calls to read
  and write data; a narrow waist; believed feature complete; what can
  be built on them is not offered by Db. Before: Db class, two
  paragraphs and a list. After: Db class, one paragraph. **reworded**.


B. Opening a database (Db class, "Opening a database")
------------------------------------------------------

* **B1.** A Db runs on one stream, the AppendOnlyStream that
  DbBuilder.mainStream() takes: a FileStream for a directory (the Pub
  API's), a MemoryStream in memory. Before: Db class; mainStream().
  After: home Db class, unchanged; mainStream() unchanged (its
  parameter). **dup**.
* **B2.** A Db's user calls only the streams' constructors; the Db
  reads and appends through AppendOnlyStream. Db class, unchanged.
* **B3.** The Db closes the stream at stop(), close() and a start that
  throws; the application does not close it, but if DbBuilder.build()
  throws. Before: Db class; mainStream() ("The Db closes the stream at
  its stop() or close()"). After: home Db class; mainStream() unchanged.
  **dup**.
* **B4.** FileStream's constructor throws IOException, a
  DirectoryInUseException for a directory another stream has open.
  Before: Db class; stop() (until close() has returned). After: Db
  class, unchanged; stop() unchanged (when).
* **B5.** The builder's defaults: the system clock and a cache budget
  of 200 MB. Before: Db class; DbBuilder class; clock();
  cacheSizeIndicator(). After: home DbBuilder class, unchanged; Db
  class links to DbBuilder; clock() and cacheSizeIndicator() unchanged
  (their parameters). **dup**.
* **B6.** Of the builder's other methods id() and createdTxt() are the
  Pub API's, the rest for tests. Before: Db class; DbBuilder class.
  After: home DbBuilder class; Db class links. **dup**.
* **B7.** A new database has a startup distance of 50 MB; only
  setStartupDistance() sets another, also right after the creating
  start; no builder method (028-13). Before: Db class; DbBuilder class;
  setStartupDistance(); getStartupDistance() (50 MB). After: home
  setStartupDistance(); Db class "50 MB" with a link; DbBuilder class a
  clause with the link; getStartupDistance() unchanged. **dup**.
* **B8.** The maximum node size is 30 for every database, by both APIs,
  no public method sets it (026-08); the stream keeps it; a start
  refuses another size; 8, 14 and 62 only in BergDB's own tests.
  Before: Db class; DbBuilder class; start() `@throws
  StreamFormatException`. After: home Db class, unchanged; DbBuilder
  class a clause with the link ("no public method", the sizes of the
  tests); start() unchanged. **dup**.
* **B9.** The example (try-with-resources, put, execute, sync, getOne,
  getMany). Db class, unchanged.


C. Keys and values (Db class, "Keys and values")
------------------------------------------------

* **C1.** A key is an array of bytes, its bkey; the calls take and give
  segments, Keys.toSegments() and Keys.toBytes(). Before: Db class;
  getOne() `@param keySegments`; Trans.Builder.put(long[], ...). After:
  home Db class; the others unchanged (clauses). **dup**.
* **C2.** Any bytes make a key, the empty array too; a String key is
  never empty. Before: Db class; Trans.Builder.put(byte[], byte[]) ("so
  is an empty key"); the String calls' `@throws
  IllegalArgumentException` (an empty String key). After: unchanged.
* **C3.** getMany()'s order: the unsigned order of the keys' bytes,
  with the examples. Before: Db class; getMany(). After: home Db class;
  getMany() unchanged (a clause). **dup**.
* **C4.** A key has at most 111 bytes. Before: Db class, "Keys and
  values" and "Limits"; MAX_KEY_BYTES; Trans.Builder class and its
  methods' Throws. After: home "Limits"; the others clauses, unchanged.
  **dup**.
* **C5.** A key is stored as a path of key nodes, a level for each 7
  bytes; it costs memory, stream bytes and time in proportion to its
  length, many times a value of that length. Before: Db class, with the
  history of release 2026.5 (a key of 1 MB, 2.6 to 5.8 s). After: Db
  class, citations 024-17 L2 and 021-16 Q1 kept. **history**.
* **C6.** Segment trees; a key of exactly 7, 14 or 21 bytes ends with an
  empty segment; a prefix that only one key has costs a key node of
  about 226 bytes of heap, a KV about 130; a random key of L bytes pays
  L / 7 nodes; one byte of a fixed-width key can add or save a node.
  Db class, unchanged.
* **C7.** The heap with noEvict(): about 131 K + 230 T and the values
  in key order, K's constant 181 in random order (024-08, sections 5
  and 7); with eviction near the budget (section 8). Db class,
  unchanged.
* **C8.** Keep keys short, large data in values, keys written together
  sharing their start. Db class, unchanged.
* **C9.** A value is an array of bytes, the empty array a value, not a
  delete; Trans.Builder.delete() removes a value. Before: Db class;
  Trans.Builder.put(byte[], byte[]); Trans.Builder class. After:
  unchanged. **dup**.
* **C10.** A put of a null value is refused with
  IllegalArgumentException. Before: Db class; "Errors" (null
  arguments); Trans.Builder class; the put methods' Throws;
  ValueTransformation.transform() (a null given directly). After:
  unchanged; the rule for null arguments has its home in "Errors".
  **dup**.
* **C11.** A value has at most 8 MiB, a transaction's keys and values
  at most 32 MiB. Before: Db class, "Keys and values" and "Limits";
  the constants; Trans.Builder. After: home "Limits"; the others
  unchanged. **dup**.


D. Threads (Db class, "Threads")
--------------------------------

* **D1.** A Db is for any number of threads; execute(), getOne(),
  getMany(), getTrans(), sync() and the settings may be called from
  several, with no lock of the application's. Unchanged. **kept**.
* **D2.** Transactions run one at a time, each whole; reads run in
  parallel with each other and with a transaction. Unchanged.
* **D3.** A read's actual lookup time: the time asked, or the last
  committed transaction's if earlier; Long.MAX_VALUE the latest state.
  Before: "Threads"; getOne() `@param lookupTime` ("Use Long.MAX_VALUE
  to lookup the state at the latest possible time") and `@param gd`.
  After: home "Threads"; getOne()'s parameter one sentence. **dup,
  reworded**.
* **D4.** The state at a time holds every transaction at or before it,
  never a part; no later transaction gets a time at or before it; a
  read at a time that currentTime() or a read gave reads the same
  state within the started Db until a cut (028-74). Before: "Threads";
  currentTime(); Trans.tt. After: unchanged in all three. **kept**.
* **D5.** GetData, GetMany and Trans.Builder are for one thread at a
  time; a GetData may be used again, a GetMany is for one call. Before:
  "Threads"; getOne() `@param gd`; getMany() `@param g`;
  Trans.Builder class. After: home "Threads", unchanged; trans() now
  cites it in a clause. **dup**.


E. Optimistic transactions (Db class, "Optimistic transactions")
----------------------------------------------------------------

* **E1.** A transaction gives its read time and the keys it read;
  execute() refuses it with RerunException, changing nothing, if a
  transaction with a later time wrote one of them; read again and
  retry. Before: "Optimistic transactions"; execute() `@throws
  RerunException`; Trans.Builder.lookupTime(); RerunException ("needs
  to be rerun"). After: home "Optimistic transactions", unchanged;
  execute()'s Throws a clause with the link; RerunException links to
  it. **dup, reworded** (execute()'s Throws).
* **E2.** The example of the retry loop. Unchanged.
* **E3.** The read time is Trans.Builder.lookupTime(), Long.MAX_VALUE by
  default, which checks nothing; give a time that currentTime() or a
  read gave. Before: "Optimistic transactions"; lookupTime(). After:
  unchanged in both. **dup**.
* **E4.** keyRead() adds a key read, with or without a value;
  addReadHash() and addReadHashes() a hash; a later put or delete of it
  conflicts. Before: "Optimistic transactions"; keyRead();
  addReadHash(). After: unchanged. **dup**.
* **E5.** addVirtualWriteHash(): a hash counted as written, with no key.
  Before: "Optimistic transactions"; addVirtualWriteHash(). After:
  unchanged. **dup**.
* **E6.** Keys are compared by their hashes: a rerun that was not
  needed is possible, a missed one is not. Unchanged.
* **E7.** A scan's range is not covered. Unchanged.
* **E8.** The database keeps the hashes of the last 96,000 to 128,000
  key writes, in memory, since its start; a read time older than they
  cover, or before the start's last recovered transaction, gives
  RerunException. Before: "Optimistic transactions"; execute() `@throws
  RerunException` ("outside the STM's retained coverage, including
  before the last recovered commit at startup (005-70, option A)").
  After: home "Optimistic transactions", with the citation 005-70,
  option A; execute()'s Throws a clause. **dup**.


F. Settings (Db class, "Settings", new)
---------------------------------------

* **F1.** A setting that decides the stream's bytes is kept in the
  stream (010-01, P2): its setter commits a small internal transaction
  under BergDB's keys, a start reads it, a restart keeps it, and the
  builder has none; the startup distance, the retain duration, the
  internal fraction. Before: setStartupDistance() ("as the setting
  decides the stream's bytes (010-P2)"); setCacheSizeIndicator() ("A
  setting that changes the stream's bytes is kept in the stream");
  setRetainDuration() ("The value decides the stream's bytes, so it is
  kept in the stream ... no builder setting"); setReclaimInternalFraction()
  ("Kept in the stream with the retain duration ... a restart keeps
  it"). After: home Db class, "Settings"; each setter a clause with the
  link. **dup**. That DbBuilder has no method for the internal fraction
  was not stated before; DbBuilder has none (checked in the code).
* **F2.** A setting that does not change the stream's bytes, the cache
  size indicator, lasts for the run. Before: setCacheSizeIndicator().
  After: home "Settings"; setCacheSizeIndicator() keeps what is its own
  (a start takes the builder's value).


G. Keys and the layers above; the Core's own keys
-------------------------------------------------

* **G1.** The Core takes any key and knows nothing of the layers above;
  a write through Db can break the Pub API's data. Before: Db class,
  "Keys and the layers above"; "The Core API" (020-22). After:
  unchanged.
* **G2.** "Your keys" (not 01 66, 01 2f or 01 25): never read for their
  meaning or changed by BergDB. Unchanged.
* **G3.** The Pub API's keys: a put or delete there is allowed; only the
  Pub API's writes keep its indexes; an object key's put can leave the
  value out of an index's scans until written again or the index made
  again; a put that keeps the indexed fields changes nothing; a delete
  leaves an entry that scans skip; other keys under "/d" and "/-" are
  reserved. Unchanged.
* **G4.** BergDB's keys, under "/#" ("/#i/", DbConstants.INTERNAL_PREFIX):
  do not write them; data that does not parse is refused with
  InternalDataException at a start or at the read that meets it; data
  that parses but BergDB did not write makes values missing from an
  index or an index disappear. Before: Db class; InternalDataException
  class; DbConstants.INTERNAL_PREFIX ("must not be used by an ordinary
  user. The Pub Layer enforces this; the Core Layer does not"). After:
  home Db class, unchanged; InternalDataException unchanged;
  DbConstants corrected (G5). **dup, found**.
* **G5.** The Core's own keys, "/#i/-sd" and "/#i/dreclaim/" with every
  key under it, are written by the Core alone; a caller's put or delete
  there is refused before anything is written, and the database goes
  on: by the Trans.Builder call (IllegalArgumentException, which spoils
  the builder), by execute() (DbException) for a key from a key
  transformation and for putLongKey() and deleteLongKey(); the Pub
  API's keys under "/#i/di" are not refused; reads are allowed (024-37;
  010-04, R5). Before: Db class, "The Core's own keys are refused";
  Trans.Builder class (the same rule in full); the Builder's put and
  delete Throws; putLongKey() (not refused there, refused by execute()
  in a transaction that is not reclaim's); execute() `@throws
  DbException`; DbConstants.INTERNAL_PREFIX ("the Core Layer does not"
  enforce the prefix: stale since 024-37). After: home Db class;
  Trans.Builder class one sentence with the link; the Throws unchanged;
  DbConstants says that the Core refuses the keys it writes itself.
  **dup, found**.
* **G6.** A value there that the Core did not write could make a
  database that never starts again (seven bytes did, until release
  2026.5). Db class, unchanged.
* **G7.** The Core writes BergDB's keys itself in every database: the
  startup distance, 4 bytes at "/#i/-sd", put by the creation and each
  setStartupDistance(), live, copied forward by reclaim (028-15); the
  retain duration and the internal fraction at
  "/#i/dreclaim/-settings.txt"; reclaim's table and row under
  "/#i/dreclaim/". Before: Db class (with the history of "/#i/-dummy");
  setStartupDistance() ("puts the new setting, 4 bytes, at the key
  "/#i/-sd", where it stays live"; the history of the meta block and
  "/#i/-dummy"); setRetainDuration() (its key); getStartupDistance().
  After: home Db class; setStartupDistance() a clause ("puts the new
  setting at the key "/#i/-sd""); setRetainDuration() and
  getStartupDistance() unchanged. **dup, history**.
* **G8.** getMany() returns these keys, getTrans() lists them,
  getTransactionCount() and getKvCount() count them. Before: Db class;
  getTransactionCount(); getTrans(). After: unchanged. **dup**.
* **G9.** In every database a key that starts with 01 25 is BergDB's:
  do not write it; skip it with a StopCondition or two scans. Db class,
  unchanged.
* **G10.** An index scan checks each value (020-10, 3.4); write through
  Db only while no Database runs on the stream; the Db under a running
  Database is not API. Db class, unchanged.


H. Limits (Db class, "Limits"; the constants)
---------------------------------------------

* **H1.** The limits are fixed, the same for every database and node
  size, checked before the go point; a transaction over one is refused,
  nothing written, the database goes on; constants of the release, a
  later release may raise them, never lower them. Db class, unchanged.
* **H2.** L2: a key at most MAX_KEY_BYTES = 111 bytes, 16 segments;
  about 100 characters; refused by the Trans.Builder call
  (IllegalArgumentException, spoils the builder), a transformed key by
  execute() (DbException); check before the call, no method needed
  (026-02, option E). Before: "Limits"; MAX_KEY_BYTES; Trans.Builder
  class and its methods' Throws; KeyTransformation.transform();
  execute() `@throws DbException`. After: home "Limits"; the others
  unchanged (each one's own exception). **dup**.
* **H3.** L4: a value at most 8 MiB; refused by the Trans.Builder call;
  a value transformation's result over it by execute(). Before:
  "Limits"; MAX_VALUE_BYTES; Trans.Builder class and puts;
  ValueTransformation.transform(); execute(). After: unchanged; home
  "Limits". **dup**.
* **H4.** L1 500 operations (one a key; a delete counts whether or not
  the key has a value, and one without stores nothing), L3 56 KiB of
  keys, L5 32 MiB; execute() refuses with DbException; L3 binds only
  on BergDB's own keys. Before: "Limits"; the constants;
  Trans.Builder class; Trans.Builder.delete(byte[]) (counts towards
  L1); execute(). After: unchanged; home "Limits". **dup**.
* **H5.** L9: one of BergDB's own keys at most 1,024 bytes, 147
  segments; putLongKey() and deleteLongKey() refuse a longer one,
  execute() one in Trans.kvs or from a key transformation; the longest
  BergDB writes is 496 bytes; older streams' longer keys are taken.
  Before: "Limits"; MAX_KEY_BYTES; putLongKey(); deleteLongKey().
  After: unchanged. **kept, dup**.
* **H6.** Larger work is split: transactions of at most 500
  operations with a marker written last; a large value in chunks and a
  manifest (024-17, 6.7). Unchanged.
* **H7.** The record limit, 2^31 - 9 bytes; the checks of 005-17 and
  005-31 are refusals before the go point; 005-31 counts a transformed
  key as the transformation gives it (028-50), a key with a value
  transformation as a put and a delete; a value transformation's result
  counts for L5 and 005-17 as a value given directly. Before: "Limits"
  (with the history of the coarse count before 028-50, RB-005, review
  rev24 R3); KeyTransformation.transform() (with the same history);
  ValueTransformation.transform(); execute() `@throws DbException`.
  After: home "Limits", the history removed, the citations kept;
  KeyTransformation a clause with the link. **dup, history**.
* **H8.** L1, L3 and L5 are checked by execute() before the write lock;
  L2 and L4 by the Trans.Builder call. The constants, unchanged.


I. Errors (Db class, "Errors")
------------------------------

All of "Errors" is unchanged (**kept**: 019-10, R6 cited 2026-11-28).

* **I1.** BergDB assumes a sound environment: correct storage, a stream
  that returns the bytes appended, enough memory and stack.
* **I2.** Checksums and checks are a best effort; damage that passes
  them gives wrong values with no error.
* **I3.** Only a cut tail is recovered; BergDB does not recover when the
  environment fails; the database fails.
* **I4.** The database fails on an I/O error or corrupt data, an
  unexpected exception of the stream, an Error in a read, a transaction
  or a sync (also the application's code it runs, a StopCondition) or
  on its own threads, and any exception after a go point. Before:
  "Errors"; execute() (after the go point; an Error anywhere; a
  warm-up read); the read methods' and sync()'s `@throws Error` and
  `@throws DbFailedException`. After: home "Errors"; execute() keeps
  what is its own (the warm-up's read, 005-30) and cites "Errors"; the
  Throws unchanged. **dup**.
* **I5.** A failed database does no more work; the call throws the
  failure (an Error as it is, else DbFailedException); every later read
  and transaction throws DbFailedException with the first failure as
  cause; nothing more is appended. Before: "Errors"; execute() ("it
  refuses every later transaction and read with a DbFailedException
  until it is restarted"); execute() `@throws DbFailedException`.
  After: home "Errors"; execute()'s sentence removed, its Throws
  unchanged. **dup**.
* **I6.** Transactions that a sync() returned for are safe; stop() and
  close() still work, sync() while the storage does. Before: "Errors";
  execute() ("stop(), close() and sync() still work"); sync() `@throws
  DbFailedException`. After: home "Errors"; execute()'s sentence
  removed; sync() unchanged (durability). **dup**.
* **I7.** End the process; the next start recovers as after a crash.
  Before: "Errors"; execute() ("The restart rebuilds it from the
  stream, which holds whole records only, as after a crash"). After:
  both unchanged (execute() adds the whole records). **dup**.
* **I8.** -XX:+ExitOnOutOfMemoryError is the advice; with a full heap a
  sync() or close() may wait (019-39). Unchanged.
* **I9.** A start that fails throws what it met and the database is
  stopped (start()). Before: "Errors"; start(). After: unchanged.
* **I10.** Everything else fails only that call: a refusal before the
  go point, a lookup time no longer available, a bad argument.
  Unchanged.
* **I11.** A null argument is refused with an IllegalArgumentException
  that names it, before anything else, by Db, DbBuilder, Trans.Builder
  and GetMany's stop conditions (020-27, Q2). Before: "Errors"; the
  Throws of getOne(), getMany(), execute(), printDag(), sync(), the
  DbBuilder methods and the Builder's methods; Trans.Builder class
  (with the history of 020-27). After: home "Errors"; the Throws
  unchanged; the Builder class without the history. **dup, history**.


J. Shutdown (Db class, "Db shutdown"; stop(); close())
------------------------------------------------------

* **J1.** The user must call stop() or close() once the Db is not used:
  stop() requests the release and returns at once, close() waits.
  Before: "Db shutdown"; stop(); close(). After: home "Db shutdown",
  unchanged; stop() and close() unchanged (their behaviour). **dup,
  kept**.
* **J2.** Nothing else releases the resources; finalize() is gone
  (005-55). Unchanged.
* **J3.** A Db not stopped keeps its threads, files, buffer and memory
  until the JVM exits; what it committed is still written within the
  buffer time (50 ms by default); its threads are daemon threads; at the
  exit what is buffered is lost, as in a crash. Unchanged (durability;
  **kept**).
* **J4.** Db is AutoCloseable: a try-with-resources block closes it with
  close(), also when the block throws, and waits (005-59). Before: Db
  class (a paragraph); close(). After: home close(), unchanged; Db class
  a clause with the link. **dup**.


K. Db's methods
---------------

getStreamLength(), getStartupDistance(), getCacheSizeIndicator(),
getRetainDuration(), getInternalFraction(), getReclaimIterationCount(),
getFirstAvailableLookupTime(), getFirstAvailablePos(), getKvCount(),
getGetOpCount(), getDurableLength(), getLastTransPosOfLastValidMetaBlock(),
newGetData(), newGetMany(), printDag(), checkNodes(), execute(Trans.Builder):

* **K1.** Each one's statements (what it returns, the writeLock of
  getStreamLength(), the units of the fraction, the first position and
  what is before it, what the counts count, the test-only use of
  checkNodes(), execute(Trans.Builder)'s IllegalArgumentException and
  IllegalStateException) are unchanged, each in its own comment.

getTransactionCount():

* **K2.** The transactions since the start, BergDB's own included, the
  parts of maintain() that write, reclaim's steps not counted apart
  (031-06), not the creating start's. Unchanged (**kept**).

setStartupDistance():

* **SD1.** Sets the startup distance, the target size of the startup
  section. Unchanged.
* **SD2.** A new database has 50 MB; only this method sets another,
  also right after the creating start (028-13). See B7; home here.
* **SD3.** The call commits a small transaction that puts the setting at
  "/#i/-sd"; a start reads it at its end; it decides the stream's bytes
  (010-P2; 028-15). Before: here, with the history of the meta block and
  of "/#i/-dummy"; Db class, G7 and F1. After: here, the history
  removed; "4 bytes" and "stays live" in G7's home. **dup, history**.
* **SD4.** The value is clamped to 10 to 10^9 bytes (MIN_STARTUP_DISTANCE
  to MAX_STARTUP_DISTANCE, the KV's range), so that tests can use any
  value; the clamped value is set, returned and given by
  getStartupDistance(). Before: the description and `@param`, `@return`.
  After: `@param` and `@return`. **dup**.
* **SD5.** Above 10^9 the take's debt could pass a record's room and
  stop the take past its deadline (028-12). Moved to `@param`.
* **SD6.** The history of the range before 028-13 (400,000 to 10^9,
  twice META_BLOCK_DISTANCE, the builder's 10 bytes): removed.
  **history**.
* **SD7.** A call whose clamped value is in force writes nothing
  (005-53). Unchanged.
* **SD8.** A value below 1 is refused with IllegalArgumentException and
  changes nothing. Before: the description (with "until 028-13, 0 was
  taken and clamped") and `@throws`. After: `@throws`. **dup,
  history**.
* **SD9.** On a database that is not active the call throws as a
  transaction does; a refused call leaves the setting. Unchanged.
* **SD10.** The take holds the actual startup distance; the deadline,
  twice the setting; a decrease or an increase applies at once; one
  call is enough (007-03 D4, 007-07); the section comes down as
  transactions are committed (007-06: about 1.4 times the dirty
  index nodes' bytes). Unchanged, in a paragraph of its own.
* **SD11.** With a finite retain duration the setting paces reclaim; a
  larger distance cuts later (026-13, U13-4). Before: here, with the
  rule (an iteration begins after more than twice the distance of
  stream); setRetainDuration() (the rule in full). After: home
  setRetainDuration(); here the consequence with the link. **dup**.
* **SD12.** A crash inside the call starts with the old setting, one
  after the record's end with the new (028-15, 028-08). Unchanged
  (durability; **kept**).

setCacheSizeIndicator():

* **CS1.** Sets the budget while the database runs (005-52), in force
  when the method returns. Unchanged.
* **CS2.** After a decrease the eviction thread evicts in batches of at
  most 2 ms between transactions until the budget (010-P3); commits and
  loads run batches; nodes changed since the startup position may exceed
  the budget; an increase does nothing. Unchanged.
* **CS3.** For this run only; no byte of the stream changes; a start
  takes the builder's value. Unchanged, with a link to "Settings" (F2).
* **CS4.** On a database that is not active it only sets the value.
  Unchanged.
* **CS5.** A value below 1 is refused with IllegalArgumentException,
  the setting unchanged. Before: the description. After: `@throws`.

setRetainDuration():

* **RD1.** The time for which old states stay available; Long.MAX_VALUE
  forever; a finite one makes reclaim rewrite and cut. Unchanged.
* **RD2.** Kept in the stream (015-87; 010-P2): a commit of reclaim's
  settings at "/#i/dreclaim/-settings.txt"; a start reads them; a
  restart keeps the value; no builder setting. Reworded with the link to
  "Settings" (F1). **dup**.
* **RD3.** In force when the method returns, from the next transaction.
  A call with the value in force writes nothing. On a database that is
  not active it throws as a transaction does; DbException on one that
  has used its ordinals or times; a refused call or a failed commit
  leaves the value. Unchanged (**kept**, re-wrapped).
* **RD4.** How commits pace reclaim (027-13, sections 1.2 to 1.7;
  011-04): iterations, the start of one, the steps, the cut, the
  smallest growth before a cut, after a mass delete, maintain(budget)'s
  pass (026-13, U13-4; 031-04). Unchanged (**kept** in part).
* **RD5.** `@param` and `@throws IllegalArgumentException`: at least one
  second, in clock units. Unchanged.

maintain(int budget):

* **M1 to M14.** Unchanged (**kept**: 028-75, 028-89, 031-06, 028-83,
  028-90, 031-08 UA-2, UA-5, UA-7): optional, the maintenance goes on at
  commits (023-04, Y10; P3); what a call continues, waits for, makes and
  begins (028-89; 027-13, 1.10); a pass rewrites every live value before
  it and cuts at its start; the calls go quiet when idle; a later write
  makes the next call begin a pass, with 028-75's figures; worth calling
  after much deleting, not after each small write; no report of what it
  gave back; the budget in cost units of about 1 kB, clamped to 100 to
  100,000, an indication only, past it by one part's work, so the
  budget bounds parts, not bytes (8,462,864 bytes in one call); the cost
  from deterministic counts (P2), the dead hand by its time; the parts,
  each an action and record (031-06), planned under the lock; a part
  waits for a commit and a commit for a part; reads go on; the call
  gives way to waiting commits, with no bound beside writers that never
  pause (UA-7), an interrupt does not end the wait; a cut's table synced
  outside the lock; nothing due writes nothing; the Throws:
  IllegalDbStateException, DbStoppingException and DbFailedException,
  a stop during the call (the parts that ran are kept, close() reports
  what the final flush did not make durable), DbException at the
  ordinals' or times' end, StreamIoException of an interrupted sync of
  a cut's table, also with the flag set before.

setReclaimInternalFraction():

* **IF1.** The bytes an iteration rewrites compared to the stream's
  growth; 0.25 by default; used from the next step. Unchanged.
* **IF2.** Between 0.001 and 0.90 inclusive; NaN and others refused
  with IllegalArgumentException, the setting unchanged (005-73). Before:
  the description. After: `@param` and `@throws`.
* **IF3.** Kept in the stream with the retain duration (015-87, F7):
  nothing written when in force; refused as a transaction when not
  active; unchanged when refused; a restart keeps it. Unchanged, with
  the link to "Settings" (F1). **dup**.
* **IF4.** Kept as an integer in units of 2^-16 (005-79), rounding, no
  double decides the stream's bytes. Unchanged.

currentTime():

* **CT1.** The clock's time, never earlier than the last transaction's
  or a time it gave, earlier than every later transaction's; a read at
  it reads the same state. Before: currentTime(); "Threads" (D4). After:
  unchanged in both (**kept**). **dup**.
* **CT2.** It holds for the started Db (028-74); after a restart a
  transaction can get a time at or before one given before; a
  committed, durable transaction's time holds across restarts.
  Unchanged (**kept**).

start():

* **S1 to S10.** Unchanged (**kept**: 005-32, 028-70, 028-40, 028-66,
  028-81, 028-88, 026-08, 005-50, 028-15, 028-30, 031-06 A3, 005-33,
  028-18, 005-30): call once, after the constructor; a start that throws
  closes the storage first, the database is stopped; a start refused by
  a check of what it reads has appended nothing, one that fails after
  can have; a start on an empty stream creates the database, durable at
  the first sync after it (with createdTxt() the start syncs); the
  Throws: StreamIoException (a stream that lacks bytes before its first
  position; another database's bytes before a gap; created.txt of
  another database), StreamFormatException (another node size, none,
  release 2026.5 or earlier, release 2026.6), DatabaseNotCreatedException,
  DatabaseMissingException, IllegalDbStateException, DbFailedException.
  The start's creation and recovery are durability text.

stop():

* **ST1.** Stops and closes without waiting (005-35); no transaction or
  read starts after it; a running transaction completes and is written.
  Unchanged.
* **ST2.** A read that runs can complete, or meet the storage as it
  closes and throw StreamIoException ("Storage is closing."); a read
  that begins after the call throws DbStoppingException; an I/O error
  of a read while the database stops is thrown so too; the database has
  not failed (020-24-09, U9-14). Before: stop() (in part);
  getOne() and getMany() `@throws StreamIoException` (in full, each).
  After: home stop(); getOne() and getMany() a clause with the link.
  **dup**.
* **ST3.** A thread of its own writes what is buffered, closes the
  streams and ends their threads, typically within a second; not a
  daemon. Unchanged (**kept**).
* **ST4.** Every returned transaction is written and, with a file
  storage, forced; only close() waits. Unchanged (**kept**).
* **ST5.** Returns at once; if its thread cannot be made it closes on
  the calling thread and throws (019-39). Unchanged.
* **ST6.** close() waits and reports a failed flush or close (005-73,
  F5). Unchanged.
* **ST7.** Several calls from several threads are safe; only the first
  of stop() or close() has an effect. Unchanged.
* **ST8.** Start another database on the directory only after close()
  has returned (005-63); a FileStream on it is refused before.
  Unchanged.
* **ST9.** What stop() did until 005-35: removed. **history**.

close():

* **CL1 to CL6.** Unchanged (durability; **kept**): stops as stop() and
  waits until closed, also when stop() or another close() began it
  (005-35); within a transaction it closes at once; several calls are
  safe; AutoCloseable's close() (005-59, home of J4); a failed final
  flush or close throws StreamIoException, also an earlier unreported
  storage failure (019-09); after DbFailedException it returns
  normally.

getOne():

* **GO1.** Gets a key's value by exact match; the fastest get, no
  allocation. Reworded.
* **GO2.** The array returned is the database's own when in memory; do
  not change it; the Pub API returns it too (015-47). Unchanged.
* **GO3.** `@param lookupTime`: Long.MAX_VALUE reads the latest state.
  Reworded (D3).
* **GO4.** `@param keySegments`, `@param gd` (one thread at a time,
  reusable, actualLookupTime, tpos, reclaim's copy). Unchanged.
* **GO5.** Returns null if the key has no value. Unchanged.
* **GO6.** IllegalArgumentException for null arguments or no segment.
  Unchanged.
* **GO7.** IllegalDbStateException when not active (DbStoppingException
  after stop() or close()). Before: two sentences that said the same.
  After: one. **reworded**.
* **GO8.** DbFailedException; Error; LookupTimeNotAvailableException
  (also a cut that overtakes the read); StreamFormatException while
  stopping. Unchanged.
* **GO9.** StreamIoException while stopping (ST2); while active an I/O
  error is a DbFailedException with the StreamIoException as cause.
  **dup** (ST2).

getTrans():

* **GT1.** Reads the transaction at a caller's position: GetData.tpos or
  Trans.tpos. Unchanged.
* **GT2.** 'tpos' must be a transaction's position, the caller's
  responsibility; another is the caller's mistake, refused with
  IllegalArgumentException, the database goes on (021-27; R5). Before:
  the description and `@throws IllegalArgumentException` ("The position
  is the caller's responsibility"). After: the description. **dup**.
* **GT3.** Nothing tells a position inside a record from a record's
  start: well-formed bytes there give a StoredTrans of no real
  transaction. Before: `@throws IllegalArgumentException`. After: the
  description, beside GT2.
* **GT4.** Connection.transactionInfo() reads with Internal.getTrans(),
  where such a record is damage. Unchanged.
* **GT5.** A get can give a record not yet appended whole; the call
  waits for the writer (021-13). Unchanged.
* **GT6.** What the StoredTrans gives; a delete without a value is not
  listed; reclaim's copies with the copy mark and reclaim's keys in a
  commit's or a part's record; a copied value's tpos; how to find the
  writer of a copied value (021-17). Unchanged (**kept**: 031-06,
  031-08 UA-6).
* **GT7.** `@throws IllegalArgumentException`: negative, not a multiple
  of 8, in a meta block, at or past the end; nothing read; bytes that
  are not a committed record (021-27), the StreamFormatException as
  cause; not taken for damage, damage at a transaction's position
  refused so too; the walk before a size over 1 MiB is believed
  (028-55, 028-56; Q27-1). Before: with "Since 2026-11-12" and "as it
  was (the database failed)". After: the date and the history removed,
  021-27 cited. **history**.
* **GT8.** DbFailedException; Error; LookupTimeNotAvailableException.
  Unchanged.

getMany():

* **GM1.** KVs in increasing or decreasing key order (C3), at g's
  lookup time (D3). Unchanged but "Gets" for "Get".
* **GM2.** `@param g`: a new GetMany for each call. Unchanged.
* **GM3.** The Throws as getOne()'s (GO6 to GO9), with
  IllegalArgumentException for a null stop condition, a startKey with
  no segment, a result not empty, an endKey on a backward scan
  (021-28), an unknown answer of the stop condition; an Error also from
  the StopCondition. Unchanged but GO7 and GO9's wording.

sync(SyncLevel), sync(long, SyncLevel):

* **SY1 to SY5.** Unchanged (durability; **kept**): waits until the
  last transaction written, or every byte up to 'pos', is durable at the
  level; SyncLevel.NONE returns at once; 'pos' is a lastPos or 0;
  005-44's account; IllegalArgumentException for a null level;
  DbFailedException if the storage failed, after another failure a sync
  of the earlier transactions still works; Error; StreamIoException if
  interrupted or stopping.

execute(Trans):

* **EX1.** Executes a transaction with the optimistic check of its reads
  (the STM; E1); assumption: t.kvs is sorted. Reworded.
* **EX2.** Everything that may refuse it is checked before the go point,
  nothing changes before it; a refused transaction leaves the database
  as it was. Unchanged.
* **EX3.** After the go point nothing refuses or is undone; an exception
  there is a failure of the storage, the JVM, memory or a bug; the
  database fails (005-01). Unchanged, with the link to "Errors" (I4,
  I5, I6 removed here).
* **EX4.** The restart rebuilds it from whole records. Unchanged (I7).
* **EX5.** A warm-up read that fails on the storage fails the database
  (005-30); so does an Error anywhere in the call (019-10). Unchanged.
* **EX6.** The Throws: IllegalArgumentException; IllegalDbStateException
  (DbStoppingException, the warm-up's read at a stop, 028-83, **kept**);
  DbFailedException (and whether the transaction is in the stream is
  known after the restart); Error; StreamFormatException; StreamIoException
  (**kept**); InternalDataException; DbException (the list of refusals,
  re-wrapped, words unchanged). Unchanged.
* **EX7.** `@throws RerunException`: reworded with E1 and E8 as its
  home; 005-70 option A cited. **dup, reworded**.

builder(), trans():

* **BT1.** builder() creates a DbBuilder, the only public way to make a
  Db. Before: "a Db.Builder" (no such class). After: "a DbBuilder".
  **found** (fixed).
* **BT2.** trans() creates a transaction builder for this database;
  one thread at a time (D5, a clause with the link). Reworded.


L. DbBuilder
------------

* **DB1.** Db.builder() gives one; start() builds and starts the Db; the
  user sets the stream and may set the clock and the cache size
  indicator; the defaults (B5). Unchanged.
* **DB2.** No method sets the startup distance (028-13; B7). Before:
  with "a new database has 50 MB, and Db.setStartupDistance() changes
  it, also right after the start that creates the database". After: a
  clause with the link. **dup**.
* **DB3.** No public method sets the maximum node size, 30 for a user's
  databases; 8, 14 and 62 for BergDB's tests (B8). Before: with "the
  stream keeps it, and a start refuses a database of another size".
  After: a clause with the link to Db's "Opening a database". **dup**.
* **DB4.** id() and createdTxt() for the Pub API, the rest for tests;
  the test members are internal; the example in Db; the Core API's
  paragraph (A1). Unchanged.
* **DB5.** clock(): the default; IllegalArgumentException for null
  (020-27, Q2; the history of where it was refused before removed).
  **history**.
* **DB6.** cacheSizeIndicator(): 200 MB by default; below 1 refused as
  Db.setCacheSizeIndicator() refuses it (020-27; the history removed).
  **history**.
* **DB7.** mainStream(): sets the stream "main", replaces one set
  before; FileStream or MemoryStream; the Db closes it (B3); null
  refused, the stream set before kept (020-27, Q2; the history
  removed). **history**.
* **DB8.** stream(name, stream) and stream(name, stream, bufferSize,
  bufferTime): one stream (005-11), another name refused with
  IllegalStateException; the buffer's sizes and time. Unchanged.
* **DB9.** createdTxt(): the file; the comparison of its ID with the
  stream's (028-81); what it holds and when it is written (028-88);
  IllegalArgumentException for null (020-27, Q2; the history removed).
  "(of possible)" corrected to "(if possible)". The rest unchanged
  (**kept**).
* **DB10.** id(), testId(), systemClock(), hasStream(), build() (no
  stream: IllegalStateException), the test members (evictionSchedule(),
  audit(), secondTopOrdinal(), noEvict(), testSetup()): unchanged.
* **DB11.** start(): as build() and Db.start(); its two Throws named no
  condition, now "As Db.start()". **found** (fixed).


M. Trans and Trans.Builder
--------------------------

* **T1.** Trans: data for executing a transaction; the form preferred by
  Db; may be reused by one thread, only for a significant benefit
  (Db.java keeps 'kvs' for a rerun). Unchanged.
* **T2.** tt, tpos, lastPos, nextPos: set by execute(), with their
  meaning (tt the only way to learn a transaction's time). Unchanged.
* **T3.** A value's array is not copied; it is the database's; the Pub
  API copies (015-47). Unchanged.
* **T4.** A Builder is for one thread at a time (D5). Unchanged.
* **T5.** One operation a key: of the calls on a key the last one, a
  put or a delete; a delete after a put deletes, a put after a delete
  puts (024-10, section 3, R1; Frans, 2026-11-10). Before: Builder class
  (in full, with the history of release 2026.4, 015-40); build() (in
  full, with the same history in other words). After: home build(), the
  history removed, 015-40 cited; the class a clause. **dup, history**.
* **T6.** The key is the key as written: key transformations that make
  two keys one refuse the transaction in execute() with a DbException,
  nothing written, the KVs as they were (024-16). Before: Builder
  class; build(); put(long[], KeyTransformation, ...);
  KeyTransformation.transform(); execute() `@throws DbException`.
  After: home Builder class; build() a clause with the link; the others
  unchanged. **dup**.
* **T7.** The limits at the Builder's calls (L2, L4) and at execute()
  (L1, L3, L5). Before and after: Builder class, unchanged; home Db's
  "Limits" (H2 to H4). **dup**.
* **T8.** The Core's own keys at the Builder (G5). Before: Builder class
  in full. After: one sentence with the link; "The Core's own writes
  there use package-private calls" kept. **dup**.
* **T9.** A null key, value, read key or hash array is refused, nothing
  added (020-27, Q2). Before: with the history of what a null did.
  After: the history removed. **history**.
* **T10.** A refused call spoils the builder (Frans, 2026-11-12; 024-26,
  U26-5): the rule, the IllegalStateException and its message and
  cause, every later call; make a new builder; a Trans built before is
  not changed. Home Builder class, unchanged but the sentence "Until
  2026-11-12 the builder went on ...", removed. **history**. The
  methods' Throws cite it, unchanged.
* **T11.** The methods: put(byte[], byte[]), put(long[], byte[]),
  put(long[], KeyTransformation, byte[], ValueTransformation),
  putLongKey(), deleteLongKey(), put(String, String), put(String,
  byte[]), lookupTime(), keyRead(long[]), keyRead(String),
  addReadHash(), addReadHashes(), delete(String), delete(byte[]),
  delete(long[]), addVirtualWriteHash(): each one's description and
  Throws unchanged (putLongKey() and deleteLongKey() **kept**, L9).
* **T12.** build(): its IllegalStateException when spoiled, the message
  and cause. Unchanged.


N. The transformations, Kv, DbConstants, the exceptions, StartInfo
------------------------------------------------------------------

KeyTransformation.transform():

* **KT1.** What it may change (the key, the write hash) and read (tt);
  nothing else. Unchanged, after a new first sentence of what it does.
* **KT2.** A transformation that changes the key sets the write hash to
  the new key's; execute() does not compute it again; it is the hash of
  the conflicts. Before: "(Db, "Threads")". After: "(Db, "Optimistic
  transactions")". **found** (fixed).
* **KT3.** It runs under the write lock at the transaction's time before
  the go point, in Db.transformKeys() (024-16). Before: with "until
  024-16 after the go point". After: the history removed. **history**.
* **KT4.** A RuntimeException refuses the transaction with a DbException
  (the cause), keys and write hashes back, nothing written, the
  database goes on (026-06; R5). Before: with "until 026-06 the
  exception failed the database". After: the history removed.
  **history**.
* **KT5.** An Error fails the database ("Errors"). Unchanged.
* **KT6.** The new key is checked after the transformations: L2, L3,
  DbException, nothing written (024-24). Before: with "until 024-24 the
  new key was not checked, 015-51". After: 015-51 cited, the history
  removed. **dup** (H2), **history**.
* **KT7.** Every key transformation first, then the sort, then the puts
  (023-08, section 7, Q4); two KVs with the same key refuse the
  transaction, keys and hashes back (024-16, T6). Unchanged. **dup**.
* **KT8.** The dirty index nodes counted with the transformed keys; a
  transaction over a record's room refused (005-31, 028-50). Before:
  with "until 028-50 ... the key as written". After: the history
  removed. **dup** (H7), **history**.

ValueTransformation:

* **VT1.** A transformation of a value after Db.execute() is called (for
  example an increment without a read). Before: "DB.execute()". After:
  "Db.execute()". Typo.
* **VT2.** Transforms the value; the previous value is available.
  Unchanged ("Transforms" for "Transform").
* **VT3.** It runs in execute() under the write lock at the
  transaction's time, after the key transformations, before the go
  point, one at a time in key order; the previous value is the one
  before the transaction; it should be quick (026-06). Unchanged.
* **VT4.** A RuntimeException refuses the transaction with a
  DbException, nothing written (R5); a result over L4, or over L5 with
  the others, refuses it so; the KVs get their values back, so that the
  Trans can be run again; an Error fails the database. Unchanged but the
  history "Until bergdb 026-06 (release 2026.5) ... failed the
  database", removed. **history**.
* **VT5.** A null result deletes the key, not refused; a delete without
  a previous value stores nothing and is not listed (028-04). Unchanged.

Kv, StartInfo, InternalDataException, DbStoppingException, StoredTrans,
StoredValueNode:

* **KV1, SI1, IE1, DS1, STR1, SVN1.** Unchanged: Kv's arrays are not
  copied and must not be changed; StartInfo's fields; InternalDataException
  for missing or bad internal data; DbStoppingException when the
  database is stopping; StoredTrans's tt, tpos, lastPos,
  getValueNodes(); StoredValueNode's getKey(), getValueNode(), isCopy().

DbConstants.INTERNAL_PREFIX:

* **DC1.** "/#i/": internal data; an ordinary user must not use it; the
  Pub Layer enforces this. Unchanged.
* **DC2.** The Core Layer does not enforce it. Stale since 024-37: the
  Core refuses the keys that it writes itself. After: "the Core Layer
  does not, but for the keys that it writes itself", citing Db's two
  sections and 024-37. **found** (fixed).

RerunException:

* **RE1.** Thrown when a transaction needs to be rerun; now cites Db's
  "Optimistic transactions" (E1).



Second pass (2026-11-30)
------------------------

The first pass's homes hold, but for the entries below, changed by the
second pass (commits 06914a34 and 67c66b56). The texts of 2026-11-27 and
later that the first pass kept are open in it but for maintain()'s text
of 028-75, "Errors" and the text on durability, recovery and the tail.

* **F1.** "Settings" no longer says that DbBuilder has none: no place
  said so of the internal fraction before. "No builder setting" stays in
  setRetainDuration() (RD2) and, for the startup distance, in DbBuilder's
  class comment and setStartupDistance() (B7).
* **H5.** L9's "since 2026-11-28" removed, in Db's "Limits" and in
  Trans.Builder.putLongKey(). **history**.
* **K2.** getTransactionCount(): "since bergdb 031-06" removed, 031-06
  cited. **history**.
* **RD4.** How commits pace reclaim: what a caller needs (iterations
  begun at commits after twice the startup distance of growth and a
  quarter of the duration, steps within the internal fraction, the cut,
  the growth before a first cut, after a mass delete); the rules in full
  in their home, 027-13, sections 1.2 to 1.7 (read: section 1.2's rules
  B and S, 1.3's cut point, 1.6's conditions); what maintain(budget) does
  in its home, maintain(). **dup** (maintain()).
* **IF4.** The units of 2^-16: one sentence, home 027-13, section 1.1
  (read: f in units of 2^-16, round(x * 65,536), halves up), the example
  of 0.1 kept.
* **M1 to M14.** maintain(): 028-75's paragraph unchanged. The budget's
  count from deterministic counts (P2) and the dead hand: unchanged, with
  027-13, section 1.10 cited (read: the cost of a part, never split, the
  dead hand charged by its time). The parts: what a part is (an empty
  internal transaction with its own time, one record, the first of M1 to
  M6 due, planned from the stream before it) has its home in 027-13,
  section 1.10 (read: it says each of these); the method keeps "each an
  action of its own with one record, through the path of a commit". The
  code names maintainPart() and Reclaim.planPart removed. The giving
  way, the commit that waits for one part, no bound under commits
  without a pause, the interrupt: unchanged. The Throws: three tags in
  place of one that named three exceptions (the doclint error), the same
  words: IllegalDbStateException (not active), DbStoppingException (a
  stop, with 028-83's and 028-90's text), DbFailedException (failed);
  "Until bergdb 028-83 also at a stop" removed. **found** (fixed),
  **history**.
* **S1 to S10.** start(): what a start checks and reads, and each
  refusal in full, cited to 027-11, section 1 (read: 1.2's steps 1, 2, 3,
  4 and 6 and 1.10 state the refusals of created.txt, of an incomplete
  creation and of a missing database, of other versions, of the node
  size, of the files before a gap and of a stream that lacks bytes). The
  history removed: 005-32's date, the copies to replicas until 005-11,
  the finalizer before 005-32, DatabaseNotCreatedException until 028-88,
  "since 2026-11-28". "The start writes nothing" or "has deleted and
  written nothing", in four Throws, stated once in StreamIoException's
  ("refused before anything is deleted or written") and by the main
  text's rule that a refused start has appended nothing (kept, recovery).
  The node size "30 but in BergDB's own tests" cites "Opening a
  database" (B8). DatabaseMissingException's "created.txt is written
  only once the creation's records are durable" cites its home,
  DbBuilder.createdTxt(). The creation's durability and recovery's
  completion: unchanged. **dup, history**.
* **GT6.** getTrans()'s copies: "Since bergdb 031-06 (one record an
  action)" removed, 031-06 and 027-03, section 8.5 cited (read: one
  record an action); UA-6's figures shortened to "up to 60 value nodes
  listed for 20 puts"; the rest unchanged. **history**.
* **EX6.** execute()'s DbException: the same refusals; "its KVs are left
  as they were", said three times, said once for the same three cases (a
  value transformation's refusal, 005-31's count, two keys made one).
  **dup**.
* **DB9.** createdTxt(): "It has no line "crypto key:" since 2026-11-27"
  removed (the lines it holds are listed below it); the refusal of
  another ID a clause citing Db.start() (028-81), its home. The text on
  when it is written and written whole: unchanged. **dup, history**.


Review fixes (2026-11-30)
-------------------------

Homes after the fixes of the review of both passes (readme, section 9):

* **A4.** A Db "should not be used directly unless the highest
  performance or a feature that the Pub API does not give is really
  needed": the rule restored as a rule, not a description of its users.
* **A5.** "Functionality that can be provided by using the Core API
  should not be offered by this class": the design rule restored, with
  its scope, the Core API.
* **F1.** "Three settings that decide the stream's bytes are kept in the
  stream": not every such setting (the node size and the database ID are
  in the meta block). Each setter commits a small transaction of its own,
  an internal one for the retain duration and the internal fraction
  (Reclaim.setSettings: isInternal); setStartupDistance()'s is not
  internal (Db.putStartupDistanceKv(newDistance, false)).
* **B7, DB2.** DbBuilder: "No method of the builder sets the startup
  distance".
* **S1 to S10.** start(): "writes nothing, neither to the stream nor
  created.txt", for the causes of StreamIoException, StreamFormatException,
  DatabaseNotCreatedException and DatabaseMissingException, and "deletes
  nothing" for StreamIoException's, stated once in the body: before the
  first pass each of the four Throws said it.
* **GT6.** getTrans(): "the record of each part of maintain(budget) that
  writes", as before the second pass.
* **T5.** Trans.Builder: "(build(); bergdb 024-10, replacing 015-40 and
  020-24-09, U9-12)": 024-10 replaced their rule (024-10's readme).
* **KT6.** KeyTransformation.transform(): "(bergdb 024-24, replacing
  015-51's rule)": 015-51 left the new key unchecked, 024-24 checks it
  (015-51's readme; 024-24's readme).

Counts
------

Counted by a script over this file's entries of A to N, after the
first pass (2026-11-30); the second pass changed the entries listed in
its section, not their number:

* Entries: 185; statements: 237, an entry of a range (M1 to M14, S1
  to S10, CL1 to CL6, SY1 to SY5) counted by its numbers, K1 as its 17
  methods and the line of Kv to StoredValueNode as 6.
* Marked **dup**: 59 entries, 47 statements once each (an entry such as
  GO9, RD2, IF3, DB2, DB3, EX7, T8 and KT6 to KT8 is another place of a
  statement whose home has its own entry, and A4 is A1's). Of the 47,
  22 are now stated in full once and cited in a clause elsewhere: A1
  (with A4), B5, B6, B7, B8, D3, E1, E8, F1, G5, G7, I4, I5, I6, J4,
  SD4, SD8, SD11, ST2, GT2, T5, T6. The other 25 keep their places: a
  method's own exception, parameter or rule, which the entry's rule
  keeps in the method, already short and citing the home.
* Marked **history**: 20 entries, the history removed and the
  citations kept.
* Marked **found**: 6 entries, 4 fixes (BT1, DB11, KT2, DC2, the last
  also behind G4 and G5); the readme's "Found" has them and the cases
  not fixed.
* Marked **kept**: 22 entries, text that 028-95 does not change.
