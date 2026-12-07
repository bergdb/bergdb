# 035-10. Storage units: a proposal for the way forward

Created 2026-11-30 by Frans Lundberg. Status: open; stage 1 chosen by
Frans (2026-12-07, section 10), in work on a branch: its design is
035-11, its build's record 035-12.

One way to take the concept of storage units (035-05) into BergDB,
proposed at Frans's request of 2026-11-30. It rests on a study of the
code and the items on `main` at `000fa395` (read, not run; section 12)
and on the readings 035-04 and 035-06 to 035-09. It was written as a
proposal, and its text stands as written; the decisions it asked of
Frans are in section 10, with what he decided on 2026-12-07. Where it
differs from 035-05, section 6 says where and why.


## 1. In short

* **A unit is an append, not a structure in the bytes.** The storage
  layer hands its provider at most W = 8,000,000 bytes at a time, whole
  records (a record too large for one append goes in forced parts),
  and each append is forced before it returns. The stream's bytes do
  not show where a unit ended.
* **The atom in the bytes is the record.** Each record gets a check of
  all its bytes, its position and the database's ID, in four bytes that
  are padding today. No record changes its size or its position.
* **Why not a unit's header in the stream:** P2. Where a unit ends is
  decided by timing and by durability, and P2 says that neither decides
  a byte (section 2.1). With the check on the record, P2 stands as it
  is. In its draft of 2026-11-27 the statement stands too; only the
  words of its first limit, which name what a crash leaves, follow the
  new contract.
* **A start drops the tail, and appends nothing.** It walks the records
  from a meta block that lies more than W before the end, takes every
  record that is whole, and has the provider end the stream there, if
  what follows is no longer than a crash can leave; else it refuses,
  as today. The completion of a cut record, the failed record and the
  zero-tail rule go.
* **The provider's contract is the weak one:** the bytes of an append
  that has returned stay as written; what follows them after a crash
  can be any bytes that the storage had. One operation is added to
  `AppendOnlyStream`, a cut of the tail at a start, and per-append
  forcing off is removed.
* **`FileStream` cuts without changing a file:** it begins a new file
  at the cut's position, and the file before it is read up to there.
  No file is truncated, at a start or ever; the bytes that a start
  drops stay where they are. Truncation would free them, and a file
  system that shows freed bytes in a later torn append (035-02) could
  bring the dropped records back at their own positions, where they
  hold every check (section 3.7).
* **Two stages.** Stage 1 is all of the above: the contract, the
  record's check, the start and the new file at a cut. Stage 2 gives
  every run that appends a file of its own, with a nonce outside the
  stream's bytes: the base for encryption by position and a candidate
  that closes 028-78. Stage 2 is sketched, not designed.


## 2. What the study found

The facts that shape the proposal, each with its source.

### 2.1. P2 excludes a unit's mark in the stream

* **P2** (010-01): "The bytes of the stream are a function of the
  accepted transactions, their contents and their order, and nothing
  else: not of timing, threads, restarts or the state of the cache."
  Its draft for 2026.7 (031-06, `p2-draft.md`, section 3): one record
  an action; "Nothing else decides a byte: not the clock after the
  action's time is taken, not timing or threads, not the cache, not
  durability"; "Nothing is appended between two actions, and a start
  appends nothing." README.md states the principle to users.
* **A unit ends by timing and durability**: when a `sync()` waits,
  when 2.5 MB are buffered, or after 50 ms (`BufferedStream`). Today
  these decide only where an append ends, which no byte shows: 005-48
  recorded that group commit moves "only the cut points between chunks
  ..., not the bytes", and `StreamDigest` checks it.
* **So a unit's header, trailer or check in the stream breaks P2**, in
  two ways: its bytes depend on where the unit ended; and, as it takes
  positions, every later record's position, and with it the IDs and
  pointers in the records, depends on it too.
* **A value of a start in the stream breaks it as well.** 028-78's
  option (b) notes that an ID of the start that wrote the bytes "makes
  bytes depend on a value not in the stream before them, which the
  deterministic stream of 031-06 excludes". 035-09 (section 5, question
  1) asks the same of SQLite's salts.
* **Outside the position space a unit's mark has a cost of its own.**
  * A frame around each unit in a file, not counted in positions,
    makes the file offset of a position depend on the number of units
    before it: a node's read by position alone would need an index of
    units.
  * A second file of unit marks needs a second force for each unit.
  * A file for each unit, named by its first position, needs no index
    beyond the list of files, but a new file costs about 10.5 ms on
    F53 against about 5 ms for a force, and a database would have a
    file for every 50 ms of writing.
* **A mark whose place no timing decides keeps P2**: one after every
  record. That is the record's own check, which the proposal takes.

### 2.2. A record's position is fixed when its transaction begins

* `ExecuteData.begin()` sets `nextVpos = nodeStream.getNextPos() + 1`
  (`Db.java`, line 5200): the IDs of a transaction's new nodes are taken
  from its record's position before the transaction runs, and a start's
  rerun takes them from the record's position again (`DbStarter`,
  line 374).
* So bytes that a unit adds before a record must be known when the
  record's transaction begins. A unit could not be closed between a
  transaction's begin and its record without moving that record.

### 2.3. Any record can be the last

* A crash can end the stream after any record, so every record holds
  what a start needs of the last one: `startupPos` and `topPos`.
* They are also read for records that are not the last: a start checks
  `startupPos` of each record it walks (`Db.checkStartupPos`), the
  trace holds each record's (`TraceExport`), and the Lean checker
  compares each with the model's (`lean/Check/Steps.lean`).
* With units in the bytes only a unit's last record could be the
  stream's last, and the two fields could move to the unit (035-05,
  section 5). With the record as the atom they stay where they are.

### 2.4. A meta block in the tail cannot be trusted

* Today's recovery begins at the record that the last valid meta block
  names (`RecoverableStream.recover()`).
* If the bytes after the last returned force are arbitrary, a block of
  the database's own can lie in them, whole, after bytes that were not
  written: a hole (005-83 made 56 such images; none started). A walk
  that begins at that block's record never sees the hole.
* The storage's files hold no mark of a force (035-07, section 3.5),
  and P2 lets the stream hold none.
* What remains is distance, as 035-07 says of 035-03's bound: if no
  more than W bytes are ever written without a force, every byte more
  than W before the end was forced. A start that begins at a block
  there begins on forced bytes. 005-83's design of 2026-11-02 had this
  window, of 8,000,000 bytes.

### 2.5. A record's size has no small bound today

* `StoredTrans.MAX_RECORD_SIZE` is 2^31 − 9, and the take
  (`TransSeq.take`) fills a record with earlier transactions' dirty
  nodes up to the cap. A user's own part is small: value nodes of at
  most 33.6 MB, and a maintenance step of at most 8.5 MB more.
* 024-17 computed a worst case of 0.95 GB for a record at the decided
  limits, and found "no provable record limit of 'a few tens of MiB'"
  (its F4). Measured records are 0.05 to 5.4 MB.
* A lower cap is possible: `recordLimit` is a variable that tests
  lower. It makes the take smaller and refuses, before the go point,
  a transaction whose bound of dirty nodes is over the limit; at a cap
  of 64 MiB that is about 108,000 nodes an action, where a legal
  transaction's bound reaches 1,675,864 (024-17). So a small cap is a
  new limit for users, and a study of its own.

### 2.6. Today's appends do not end where records end

* `NodeStream` hands a record down in one call; `RecoverableStream`
  splits it around the meta blocks; `BufferedStream` flushes at most
  half its buffer, wherever that falls; a writer that waits for room
  feeds a large record in pieces.
* `FileStream.append()` continues an append in a new file when the
  last is full, and forces each part: an append of 2.5 MB into files of
  200 kB is forced in 13 parts.
* Per-append forcing off (`FileStream(dir, false)`) is used in 39
  places, all tests, stress applications and two harnesses; the Pub API
  never turns it off. About 35 more places turn the forces into no-ops
  through `FileStreamIo`, which stays possible.

### 2.7. The meta blocks have many uses

A start's first record near the end; the database's ID, which every
record's check needs; the node size; the version and the magic bytes,
refused before any write; the checks of 028-67 and 028-79; the files
before a gap (028-66); reclaim's cut, which waits for a block after it
(M5); a record's start in the stream's middle (`Db.getTrans`). Every
stored position counts the blocks. The proposal keeps them as they
are.

### 2.8. From the readings

* **All six logs of 035-09 have a checksum over each whole record**;
  BergDB has one of the header and one of each node, and none of the
  got-dirty list or the padding (its section 4, item 1). At the first
  failure SQLite, PostgreSQL and RocksDB's default take the end;
  Kafka and etcd truncate there; BergDB refuses (item 10).
* **The last entry cannot be told from damage** (035-07, section 3.6):
  bytes that a storage lost at the end look as an append that was never
  forced. A start can bound what it drops and say that it did.
* **A committed record whose last byte becomes 0 is skipped as
  aborted**, and the records after it are taken (035-07, section 3.7).
  Without aborted records no walk skips a record.
* **After a failed force, a restart reads the failed append from the
  page cache** on ext4 and xfs, takes it, and appends after it; the
  blocks later read as other bytes in the middle of the forced stream
  (035-06, section 3.3). Not solved here (section 5).
* **No bug of 035-08 lost the forced bytes of a file that was only
  appended to and forced**: the lower contract is what file systems
  aim to keep, and its tools test it but nothing of the tail (its
  sections 3.1 and 3.4).

### 2.9. The Lean model's crash is a prefix of whole records

* `T1_crash` (`lean/SIS/Theorems.lean`): "A crash after T(k) keeps the
  first k+1 records"; the model appends one record a transaction, and
  has no bytes, torn records, fill or forces. The torn tail is a tested
  assumption beside the proofs (030-04, section 3.5, items 2 and 3).
* The trace (027-02) holds each record's `startupPos` and `topPos` and
  no bytes of a header; `TraceExport` reports an error if a restart
  appends bytes.
* The record limit of 2^31 − 9 is in proofs
  (`lean/SIS/Tree/Bound.lean`, `ReleaseFits`, `ActionFits`;
  `Contract/DirtyBound.lean`): a lower cap changes them.


## 3. The proposal, stage 1

### 3.1. The unit

* **A unit is one append of the storage layer to its provider**: bytes
  that the provider writes and forces before the append returns. One
  append at a time.
* **W = 8,000,000 bytes is the largest unit**, counted in the stream's
  bytes, meta blocks included. It bounds the bytes that are ever
  written without a force.
* **A unit holds whole records**, each with the meta blocks written
  with it: the write buffer flushes up to a record's end.
* **A large record is the one exception**: a record that does not fit
  one flush (more than W with its meta blocks, or more than the write
  buffer can hold) is written in parts, each forced, as a large record
  is written in parts today. It is durable when its last part is. With
  a record cap that fits one flush (section 2.5) the exception goes.
* **The durable length moves from record to record**: it is the
  stream's length after a whole record whose bytes are forced, the meta
  block written with the record included (a record that ends at a
  block's position is appended with that block). `sync()`, reclaim's
  cut and a later replica use that length.

### 3.2. The two contracts

**The provider's** (`AppendOnlyStream`; in place of today's "CRASHES"):

1. The bytes of an append that has returned stay as written, and a read
   returns them.
2. After a crash, the stream holds the bytes of every append that had
   returned, and after them at most as many bytes as the append in
   progress asked for. Those bytes can be any bytes that the storage
   had: a part of the append, zeros, bytes of another file or another
   place, in any mix.
3. They are not chosen: the contract does not cover a tail that holds
   whole records of this database, for these positions, other than the
   ones appended. 028-78 is that case (section 5); no check of the
   bytes tells such records from the appended ones.
4. After an open, and after a start's cut, every byte of the stream is
   durable.
5. An append that fails means that the storage has failed. Its user
   stops and makes no further append.
6. A cut of the tail at a position (section 3.3) is whole or not
   made: after a crash during it the stream ends at the position, or
   is as it was before the cut. It changes no byte before the
   position, and the bytes that a cut removed do not come back at
   their positions.
7. The front, as today (`AppendOnlyStream`, "CRASHES"; 028-66): bytes
   before a `pretruncate()` position are removed only when the bytes
   before the stream's length at that call are durable, and a crash
   moves the front forward at most to such a position.

For `FileStream` this rests on the file system (035-05, section 2): a
returned force keeps the bytes and the names that it covered; a write
does not change bytes outside its range; a crash leaves no file longer
than the append asked for; a failed force is reported.

**The database's** (what `bergdb.storage` gives the Core, and the
Core its users): after a crash the stream is a prefix of the records
appended, each whole, and holds every record below a durable length
that was reported. It holds under the provider's contract, with the
chance of the record's check (bytes of point 2 that hold it by
accident) as its one margin. This is 014-01's prefix interruption
(section 7) with records in place of bytes; for users it is what
`Database`'s Javadoc says today ("a prefix of the transactions, each
whole or not at all").

**Who owns the check:** BergDB's storage layer (`bergdb.storage`, the
framing of `RecoverableStream`), between the Core and the provider,
where recovery is today. A provider keeps the weak contract only, so a
provider for memory, for a replica or for a remote store has little to
get wrong; the Core sees the strong one.

### 3.3. The provider's interface

* `append` writes and forces, in every provider that has a device. The
  constructor's setting for per-append forcing goes. Tests that need
  speed use an I/O double (`FileStreamIo`), as about 35 do today.
* **New: `cutTail(position)`.** Ends the stream at the position: the
  bytes from there on are no longer part of it. Only a start calls it,
  before the first append after the open. `getLength()` then returns
  the position: the one case where a stream's length decreases. How
  the bytes leave the stream is the provider's (section 3.7).
* `getLength`, `getFirstPos`, `read`, `pretruncate`, `checkLeftovers`
  and `close` as today.
* A provider is told nothing of records. A provider that replicates
  sees appends, each a unit or a part of a large record, and the cut
  (section 4).

### 3.4. The record's check

* **Record format 10.** A record's last four bytes hold a CRC-32C over
  the database's ID, the record's position and all the record's bytes
  before them. Today a record ends in zero bytes of padding and the
  byte 10. A record's parts are multiples of 4 bytes (top and key nodes
  of 8, value and delete nodes of 4, got-dirty entries of 16), so it
  has 3 or 7 of those zero bytes: the check takes the last byte and
  three of them. No record's size changes, and no position. An
  independent review confirmed the count in the serializer.
* **Written by the serializer, verified where a record is read
  whole**: the start's walk, the startup section, `Db.getTrans`. It is
  a function of the bytes, the ID and the position: P2 holds.
* **Its margin**: bytes that are not a record of this database for
  this position hold it once in 2^32, if they are not made to. The
  header's 24-bit check (028-67, C3) stays for the reads of a header
  alone; it is the same CRC over the same ID and position, so the two
  are not independent, and no smaller figure than 2^-32 is claimed.
* **The node checksums stay** (031-07, N1): they check a node at its
  load, which the record's check does not. Together this is 031-07's
  option N4.
* **A meta block is checked by its value.** Every field of a block is
  decided by the stream before it, so a walk knows the 128 bytes that
  the writer writes at a block's position, and compares.
* **A record is whole** if its header and its bytes hold their checks
  and every meta block written with it is the writer's: the blocks
  inside it, and the block at its end where it ends at a block's
  position. `RecoverableStream.append()` writes that block in the
  record's own call, with the value that names the record before; the
  two are one append and are forced together, so a start takes both or
  neither. The stream then never ends at a block's position, and the
  next block has the bytes of the run without a crash (P2).
* **The commit mark and the failed record go.** The last byte is a
  byte of the check and can have any value, so every reader of it
  changes with the format (section 3.8); no walk skips a record
  (section 2.8).

### 3.5. The write path

* **The buffer is told a record's size before its bytes come** (one
  call from `RecoverableStream.append()`, which has the size), and its
  end after them.
  * A record that fits one flush waits for room for all of it, and is
    flushed whole, with the whole records before it: all that are
    buffered, up to the flush's limit, as one append of one array.
  * A record for which the buffer has no room and can make none is
    flushed in parts as it comes, as today; the durable length passes
    it only at its end. The part that ends such a record ends its
    append: no other record is in it, so that what follows a cut
    record's begin is never more than that record (section 3.6, point
    4).
  * A flush is never of nothing, and a close flushes or drops a record
    that is in the buffer in part (the writer failed inside it).
* **Rule D1 follows**: the durable length moves to a record's end
  only, the block written with the record included.
* **After a start's cut everything begins at P**: the durable length
  (`StorageManager`), the buffer's positions (`BufferedStream`), the
  end of the last transaction and of the last record (`Db`,
  `NodeStream`) and the last valid meta block that reclaim's cut rule
  reads (`RecoverableStream`) are set when recovery has ended, from P
  and from the blocks that the walk checked. Today they are set from
  the provider's length at the open. Else a record appended below the
  old length would count as durable before it is forced, a `sync()`
  could wait for the old length for ever, and reclaim could take a
  block of the dropped tail as durable.
* **For the writer the timing stays**: a transaction returns when its
  record is in the buffer, and `sync()` waits for the durable length.
  The triggers of a flush are today's (a waiting sync, a quarter of
  the buffer, 50 ms).

### 3.6. What a start does

1. **The anchor** is a meta block on forced bytes, valid, whose named
   record is at or after the stream's first position:
   * the last such block that ends at least W before the stream's end;
   * if there is none, the first such block of the stream. Reclaim
     cuts the front only when a block that names a record at or after
     the cut is durable (`Reclaim.cutRow`, `cutIfDurable`), and the
     first such block is at or before that one, so it is forced also
     where it lies within W of the end;
   * in a stream that was never cut, the first block, at 0, and the
     walk begins at 128;
   * "at least W before the end" is of the block's last byte. The
     blocks inside the anchor's named record that lie before the
     anchor name a record before the walk's begin; they are forced,
     and the walk does not compare them.
2. **The walk.** From the record that the anchor names, forward: each
   record must be whole (section 3.4). P is the begin of the first
   record that is not, or the stream's end.
3. **Nothing follows P:** the stream is what the start takes.
4. **The tail is no longer than a crash can leave:** at most W bytes
   follow P, or the record at P has a header that holds its check and
   the stream does not reach past that record's end (a large record in
   parts). The start takes the stream as ending at P.
5. **Else it refuses**, with nothing written: bytes that were forced
   are damaged or lost. `BadTailException` with the cause and P, as
   today. A stream of another record format is refused before, as
   today.
6. **The creation** keeps today's outcome (028-18, 028-80), restated
   on the walk in place of the last byte: a stream from 0 with no
   valid first block within the creation's length, or with fewer than
   the creation's two records whole from 128, is not a database
   (`DatabaseNotCreatedException`, or `DatabaseMissingException` where
   `created.txt` is there), and nothing is cut.
7. **The cut is made when the start's last check has passed**, where
   the held completion is written today (028-70): `cutTail(P)`. Until
   then the start reads the stream as ending at P and changes no byte.
8. **Durable before it counts.** Whole records after the last returned
   force may be in no forced state. The provider's contract (point 4)
   makes them durable at the open and the cut; only then is P reported
   as the durable length.
9. **The start reports the cut**: P and the number of bytes, in what a
   start returns (`StartInfo`) and to the application. No tail is
   dropped without a word (028-77, option (B)'s risk).
10. **A start appends nothing**, as P2's draft says.

**The work.** The walk reads from the anchor's record to the end: W,
a block's distance (200,000) and the records that reach into it, or
less where a large record holds several blocks that name one record.
With the default startup distance these bytes lie in the startup
section, which a start reads anyway; with a small one they are read
in addition. The bound does not grow with the database (P5).

### 3.7. How FileStream cuts a tail: a new file at P

* **A cut creates one file and changes none.** `cutTail(P)` makes the
  first file of a new *generation* of files, which begins at P: the
  file is created empty and forced, and its directory forced. That is
  the whole cut. A crash leaves the file made or not made; in both
  cases every earlier byte is where it was, and the next start finds
  the same P.
* **What a cut leaves behind** is dead: the rest of the file that holds
  P, and the files of the old generation that begin after P. They are
  not read as the stream and not changed. Reclaim's cut of the front
  deletes them, whole, as it deletes every file. Until then a person,
  or the tool of section 8, can see what a start dropped.
* **Why not truncation.** Truncation frees the bytes that it removes.
  A file system that shows freed bytes in the unforced part of a later
  append (035-02 saw a deleted file's bytes there after a kill) can
  then show a dropped tail's own whole records again, at the positions
  that they were written for, after the records that replaced the ones
  before them. They hold the header's check and the record's, and a
  start would take them: the stream would no longer be a prefix of the
  records appended. Writing zeros over the tail first does not help
  where the file system writes changed bytes to new blocks. A crash
  during a truncation over several files can also leave a gap in the
  files, or a tail that no later start can explain.
* **The rules that the files then need.** The reviews of this
  proposal (section 12) found each of them by a fault in a shorter
  description; they are stated here, not proven, and step 1 writes
  them out with the open's algorithm:
  1. *Names.* A file's name holds its first position in bytes, its
     generation's number, and the position where its generation
     begins. Today it holds the position in units of 100,000; a cut's
     position is any multiple of 8, and two generations can begin at
     one position.
  2. *The stream from the files.* The open first settles the
     generations: a file is read up to the lowest begin of a later
     generation that lies after the file's first position, else up to
     the next file of its generation, else to its length. Only then
     does it apply today's rules to the stream that results: the gap
     rule for the front (028-66) and the refusal of files that
     overlap.
  3. *Dead bytes are freed late.* A file is deleted only when the
     front has passed its last byte on the disk, not the last byte
     that is read from it. Then the positions of its dead bytes are
     far behind the stream's end, where no append is torn.
  4. *Deletes in the order of generations.* A file of a generation is
     deleted only when no file of an earlier generation is left, with
     a force of the directory between generations. Else the delete of
     a generation's files could persist before that of an older file,
     and the older file's dead bytes would be read up to a later
     generation's begin.
  5. *Sizes.* A generation's first file ends at the next boundary of
     its size class, so that the files after it are aligned as today
     and grow by today's rule.
  6. *Files without a meta block.* A generation's first file can be
     empty or short, and a dead file holds any bytes: the check of the
     files before a gap by their first block (028-66) needs a rule for
     them.
  7. *A copy by a person* in which a listed file is missing is not a
     backup, and is taken again; today such a copy is refused by the
     start or not.
* **The cost**: a cut is one new file, about 10.5 ms on F53; the dead
  bytes, at most a tail, stay until reclaim passes them; and
  `FileStream`'s open has a second rule beside the gaps, the part of
  stage 1 with the most cases.
* **This is 028-77's option (A) for the files**, strictly append-only
  with no exception, with the clean stream of (B): 035-03's (D). The
  one rewrite that today's rule for a backup by a copy names
  (`FileStream`'s Javadoc, 027-14) goes, and with it that rule's
  exception. A follower that copies files never sees a byte change.
* **Other providers** end the stream in their own way: a stream in
  memory sets its length.

### 3.8. What goes, and what stays

**Goes:**

* the completion of a cut record and of a cut meta block, the held
  writes, the rules for a later start that meets a completion (027-03,
  section 7), `tornRecordIsOwn`, `foreignBlock`, the fill's template;
* the failed record and the commit mark, and with them every reading
  of a record's last byte: `NodeStream.readRecordHeader` and
  `TransIterator` (the skip of a failed record, the format's check
  only where the byte is 10), `walkTail` and
  `RECORD_CHECK.tornHeaderFits`, `isIncompleteCreation` and
  `holdsFirstTransactionAlone` (the creation's rules),
  `RecoverableStream.append`'s check of the writer, the passing over of
  a fill's block (`readFirstMetaBlock`, `leftoverProblem`), the tests
  and the two applications that build or count such records
  (`KillBytes`, `FileHandling`), `stream-format.txt`;
* `FileStream`'s zero-tail rule, its bound of 8 MB and its truncation:
  zeros are one kind of tail, and no file is truncated;
* `FileStream`'s names in units of 100,000;
* per-append forcing off, and with it the holes with forcing off
  (035-04, section 5, question 7);
* the difference between a kill and a power loss: both leave a tail.

**Stays:** the record's header and size, every position, the meta
blocks, the node checksums, the files' sizes, the front cut, the write
buffer's timing, the Pub API, P2.


## 4. Replication and encryption on this base

Neither is designed here. What the base gives each:

* **Replication below the durable length.** A replicator that sends
  only bytes below the durable length sends whole records that the
  primary keeps after any crash: the replica is never ahead and never
  holds a part of a record (035-03, section 2.3). It can verify each
  record, as it knows the ID and the positions.
* **Replication inside the provider** (035-05, section 3) sees
  appends, not records: a replica that is sent an append before the
  primary's force has returned, or the forced parts of a large record
  that is never completed, can be ahead after a crash of the primary.
  The primary's start then cuts its tail, and the replica must make
  the same `cutTail`, of more than one append where a large record is
  cut. Who may tell a replica to cut, and what an acknowledgement
  means, are for the replication's design.
* **Replication by files** needs files that are only appended to,
  which stage 1 gives (section 3.7). A follower must still stop at the
  durable length, which the files do not show (035-03, section 2.3).
* **Encryption by position** needs a new nonce for positions that are
  written again after a cut (035-03, section 2.7). A nonce in the meta
  blocks with dummy bytes after a crash puts bytes in the stream that
  a crash decided, against P2's draft. A nonce for each file, outside
  the stream's bytes, does not; and stage 1 already gives the
  positions after a cut a file of their own. The nonce is stage 2.
* **A check without the key.** The record's check is over the stream's
  bytes; an encrypted storage needs a check of its own for a replica
  that has no key. Open.


## 5. What it does not solve

* **028-78.** Records of a deleted later copy of the database, at their
  positions, hold every check that P2 allows in the stream. Stage 1
  keeps BergDB from making such a copy itself (section 3.7); a restore
  in place over deleted files stays a stated limit (028-78's option
  (a); section 3.2, point 3). Section 7 has a candidate for stage 2.
* **Forced bytes lost at the end** look as a tail (section 2.8). The
  bound and the report are what a start can do.
* **A failed force and the page cache** (035-06, section 3.3): the
  next start in the same run of the operating system can take records
  that are not on the disk. The rule that a failed append stops the
  database does not cover that start. Open; a question for 035-03.
* **Damage of forced bytes** is outside the contract (R6), as today.
* **The lower contract's assumptions** (section 3.2) are to be checked
  by environment (035-08, section 5, on the tools).


## 6. Where this differs from 035-05

* **A unit is whole or not at all (035-05, section 1).** Here a record
  is. After a crash the whole records of a torn unit are kept, as they
  hold their checks. The stream cannot say where a unit ended (section
  2.1), and nothing needs it to: the trust in a record that holds its
  check after the last returned force is the trust that 035-05 puts in
  a whole unit there (its section 2). Fewer transactions are lost, not
  more.
* **Auxiliary data in the unit (035-05, section 5).** Not possible
  without a unit in the bytes; `startupPos` and `topPos` stay in each
  record (section 2.3). No bytes are saved, and none are added.
* **A unit holds whole transactions, never a part.** Kept for every
  record that fits one flush; a larger record is forced in parts
  (section 3.1) until a record cap that fits one is decided (section
  2.5).
* **A unit in one file.** A unit has no bytes of its own, and a cut
  touches no file, so nothing depends on a unit lying in one file. A
  unit still goes over two files where a file is full, as an append
  does today.
* **The meta blocks stay** (035-05, section 6): the anchor needs fixed
  places that no user's bytes reach (section 2.4).


## 7. Stage 2, a sketch: a file and a nonce for each run

For the release that takes the stream format, encryption and
replication together (032). Not designed; each point is to examine.

* **A new generation where a run begins to append**, not only after a
  cut: stage 1's mechanism (section 3.7), used by every run that
  appends, at the position where its start found the stream's end.
* **A nonce for each file, outside the stream's bytes**, in a header
  that the file's offsets skip. Encryption by position takes it as its
  nonce: no position is encrypted twice under one nonce, also after a
  cut.
* **A candidate for 028-78: the stored bytes of a file masked with a
  key stream of its nonce**, without a secret. The stream's bytes stay
  P2's. A deleted file's bytes, read through another file's mask, hold
  a record's check only by chance. The argument has three conditions,
  each to be made exact:
  * every run appends to a file of its own, so the bytes after the
    last returned force are in a file that the run made;
  * the file's header, with its nonce, is forced, with the file's
    name, before the file takes a record;
  * a crash while a header is written can leave a deleted file's
    header there, but no record after it, as the file is no longer
    than the write asked for; a file that holds no record is replaced
    by the next run, never appended to.
* **The mask is an encoding, not a protection against a writer who
  chooses the bytes.** It serves the faults of 035-02 and 028-78,
  where the bytes are another file's. Encryption, when it comes, is
  the same transform with a secret key, and needs a check with a key
  for more.
* **The costs:** a file for every run that appends (an application that
  starts often makes many small files, until reclaim's cut removes
  them), so `FileStream` must hold many files without an open handle
  for each; a new file costs about 10.5 ms on F53; the mask is a pass
  over every byte written and read, not measured.


## 8. The steps of stage 1

Each step lands with `before-commit.sh`; the format changes once, in
step 5.

1. **The texts.** The two contracts in `AppendOnlyStream`'s Javadoc
   and 014-01; record format 10, the walk and the anchor in 027-03 and
   027-11, exact; R6's new words. No code.
2. **The tail's model, before the code.** A test provider that, at a
   crash, replaces the bytes after the last returned append with any
   of: a prefix of every length, zeros, random bytes, another
   database's bytes, the stream's own older bytes, each alone and
   after a prefix, with a hole before whole records; and crashes
   during a cut, twice in a row, and after a start that cut, appended
   and synced. For `MemoryStream` and, through `FileStreamIo`, for
   `FileStream` (its power-loss model keeps one prefix a write today),
   where it also keeps every subset of a front cut's deletes over
   files of several generations. It fails on today's code where
   today's recovery is narrower.
3. **The provider.** `cutTail` in every provider; forcing off removed;
   in `FileStream` the names by position and generation, the open that
   builds the stream from them, the cut as a new file, and the
   zero-tail rule with its truncation removed.
4. **The storage layer.** Flushes at records' ends, W, the durable
   length at a record's end.
5. **The format and the start.** Record format 10; the walk, the
   bound, the cut, the report; recovery's completion removed.
6. **The tests.** `DbTesterTail`, `CorruptStreamTester`'s cuts at every
   byte and `FileStreamPowerLossTester` restated on the new rule, with
   the tests that read the commit mark or the durable length
   (`DbTester.testSyncWaitsForTheCommitByte`, reclaim's tests of a
   cut's durability, `CrashTest`'s oracle of a continuation); the
   stress applications off forcing off; `StreamDigest`'s digests made
   again. The trace and the Lean proofs do not change (section 2.9):
   a start that takes whole records and appends nothing is the model's
   crash. 030-04's tested assumptions 2 and 3 get the new contract's
   words.
7. **The documents.** 027-03, 027-11, 027-14, 027-15; `Database`'s
   Javadoc ("What a crash keeps", "A backup of a running database",
   where the one rewrite of a file is named) and `DatabaseBuilder`'s
   ("A start may write to the stream"); the release notes' RB-012 and
   RB-014; 028-77 and 028-67's C2 closed by the decision.
8. **Timing.** `timing.sh` before and after: the check's pass over
   each record (CRC-32C ran at about 8 GB/s on F53, 024-25), and the
   start's longer walk.
9. **A tool.** Shows a stream's end as a start sees it (the anchor, P,
   the tail's length, the cause) and the bytes that earlier cuts left;
   and cuts at P, as a start does, for a tail that a start refuses. No
   such tool exists today.

After stage 1, apart from it: the record cap as a number (section
2.5), stage 2, replication, encryption.

**The size**, from the study's counts (lines with their Javadoc):

* replaced: about 930 lines of `RecoverableStream` that only recovery
  uses (the walk, the held writes, the foreign blocks, the cut record,
  the fill, the cut block), about 175 of `FileStream`'s zero tail and
  about 100 of its forcing off;
* changed: `FileStream`'s names and its open (`checkDbFiles`,
  `createDbFileObjects`, `findFile`, `newFile`), the places outside it
  that read a file's name (`Db.streamFileAt`, the refusals' texts, the
  power-loss model), and its tests of names and sizes;
* restated: `DbTesterTail` (1,085 lines), the recovery tests of
  `RecoverableStream` and `FileStream`, `CorruptStreamTester` (1,688)
  and `FileStreamPowerLossTester` (1,726) in part, the crash tests of
  `DbTester`, `CrashTest`, three kill applications on the Core API and
  `KillBytes`, which checks the byte model;
* for comparison: 028-67's walk and checks landed as 16 files, +1,690
  and −214 lines; since release 2026.6 the tail's work added 1,895
  lines to `RecoverableStream` and 1,492 to `FileStream`.

**The gates**, as 031-06's landing had them: `before-commit.sh` at each
step; `level2.sh` to `level4.sh`, the contract's gate and the
applications (quick) at step 5 and step 6; a review of the landed
change; then `night.sh`, `week.sh` and `timing.sh`.


## 9. Risks

* **A wrong cut.** A start that takes whole records as a tail ends
  the stream before them. Against it: the bound of what is cut, the
  report, step 2's model made before the code, that a refusing start
  writes nothing, and that a cut removes no byte: until reclaim passes
  them, the records are in their file.
* **`FileStream`'s open** gets a second rule for which files are the
  stream (generations, beside gaps). It is the part of stage 1 with
  the most new cases and the least design: section 3.7's seven rules
  came from faults that reviews found, and more may be found. Step 1
  writes the open's algorithm, and step 2's model runs it on every
  subset of a cut's deletes. If it does not come out simple, decision
  2 is seen again: a start that refuses such a tail, as today, changes
  no file either.
* **The anchor after a cut of the front** has cases (section 3.6,
  point 1) that today's recovery does not have. Its argument rests on
  reclaim's rule for a cut; step 1 writes it out, and step 2's model
  tests it.
* **The write buffer** changes more than its timing suggests: a
  record's size told in advance, room for a whole record, one array a
  flush, lengths set after recovery (section 3.5).
* **A provider outside BergDB** (the Core API takes any stream) must
  implement `cutTail` and force its appends.
* **The stress applications' kills** rely on bytes that were written
  and not forced surviving a kill; with real forces they run slower.
  The cost in `night.sh` and `week.sh` is not estimated.
* **The format changes**: a database of 2026.6 or of an earlier build
  of 2026.7 is refused, as at every format change so far.


## 10. Decisions for Frans

1. **The atom in the bytes**: the record, with P2 as it is (this
   proposal), or a unit marked in the stream, with P2 changed (section
   11).
2. **A start ends the stream before a tail** that a crash can have
   left, and `FileStream` does it by a new file, with no truncation:
   028-77 as 035-03's (D), which is (A) for the files; and 028-67's C2
   with it.
3. **W**, 8,000,000 bytes.
4. **The record's check**: record format 10 (031-07's N4, in place of
   the N1 decided on 2026-11-28 under R6's provisional words).
5. **Per-append forcing off** removed from `FileStream`.
6. **A cut is reported**, to the application and in what a start
   returns.
7. **028-78**: a restore in place a stated limit in stage 1; the mask
   of stage 2 to be examined.
8. **When**: stage 1 in 2026.7 or after it; stage 2 with 032.

**Decided** (Frans, 2026-12-07): stage 1 is built, with this
proposal's choice in each decision, on a branch; no code of it lands
on `main` without Frans's word.

* **1.** The atom in the bytes is the record, with P2 as it is, for
  stage 1. The decision is seen again after stage 1: a unit marked in
  the stream (section 11) is left open. So that such a change stays
  small, the rule for what is whole at the stream's end is kept in one
  place in the storage layer (035-11).
* **2.** A start ends the stream before a tail that a crash can have
  left, and `FileStream` does it by a new file, with no truncation.
  This decides 028-77 as 035-03's (D), (A) for the files, and 028-67's
  C2 with it; both entries are closed when stage 1 lands.
* **3.** W is 8,000,000 bytes.
* **4.** The record's check is record format 10: 031-07's N4, in
  place of the N1 decided on 2026-11-28.
* **5.** Per-append forcing off is removed from `FileStream`.
* **6.** A cut is reported, to the application and in what a start
  returns.
* **7.** 028-78: a restore in place is a stated limit in stage 1; the
  mask of stage 2 is to be examined.
* **8.** Stage 1 is built now, for 2026.7, where the storage model is
  since 2026-11-30; stage 2 with 032.

The design before the code is 035-11; the build's record is 035-12.


## 11. The alternative: a unit marked in the stream

What 035-05 describes, taken as it stands, for comparison.

* **The bytes.** A unit's own data of about 30 to 40 bytes (its
  length, a check of all its bytes, `startupPos` and `topPos`), before
  or after its records; a record's header 16 to 20 bytes smaller.
* **What it gives that the proposal does not:** fewer bytes for each
  record but the first of a unit; one check for a unit and its meta
  blocks; a crash keeps a unit whole or not at all.
* **A value of the run in each unit** is a further choice, not a part
  of the unit: with it a unit of a deleted later copy fails its check
  unless the copy's run is taken as the stream's, so it needs a first
  unit of each run that a start can trust, which is not designed. It
  is the nearest the stream's own bytes come to closing 028-78, and
  it makes the bytes depend on a random value.
* **What it needs:**
  * P2 changed: the stream's bytes and positions would depend on where
    units end, so on timing and on `sync()` calls;
  * a unit closed only between transactions (section 2.2): a `sync()`
    of an earlier transaction waits for the transaction that runs;
  * `StreamDigest`, `RestartInvariance`, the trace and the Lean
    checkers given the units' ends as input, to compare streams at all;
  * every walk of records taught to pass a unit's data.
* **Its start** is the proposal's, an anchor more than a largest unit
  before the end, a walk and a cut, with one change: a meta block must
  name the begin of a unit, not of a record, as a unit's check needs
  the unit from its begin. The largest unit must hold the largest
  record, so the record cap of section 2.5 comes first.


## 12. The study, and what was not checked

Five readings by agents on 2026-11-30, of the code and the items on
`main` at `000fa395`, nothing run: the write path and the stream's
layers; the readers of each field of the stream format and what a
start reads; `FileStream`'s files, names, forces and cuts, and what
depends on its layout; the tests, the Lean model and the documents
that depend on today's recovery; and what the items record of
encryption, replication, checksums and the contract. Their facts are
cited above by class and method.

Three independent reviews, two of the proposal's first draft and one
of its correction, each against the code, found its faults, and the
text above is corrected for them:

* what the tail's bytes may not be (section 3.2, point 3);
* the anchor's exact place, and that one exists after a cut of the
  front (section 3.6);
* the lengths after a cut, and the force before P counts as durable
  (sections 3.5 and 3.6);
* the durable length at a meta block (section 3.1);
* the buffer's rules for a record's size, and the append that ends a
  record written in parts (section 3.5);
* the readers of the last byte, the creation's rules among them
  (sections 3.6 and 3.8);
* the alternatives that keep P2 (section 2.1);
* the check's margin (section 3.4);
* the replica's cut (section 4);
* the mask's conditions (section 7);
* and, the largest: a cut by truncation, which the draft had, lets a
  dropped tail's own records come back, and a crash during it can
  leave a gap in the files or a tail that no later start can explain.
  The cut became a new file (section 3.7), and a third review, of the
  corrected text, found the rules for names, for deletes and for gaps
  that the new file needs.

They confirmed the padding's count, the reading of P2 for marks at
timed places, and that a block in the tail cannot be an anchor.

Not checked:

* the anchor's rule after a cut of the front, beyond the reading of
  `Reclaim.cutRow` and `cutIfDurable` (section 3.6);
* the creation's rules restated without the last byte (section 3.6,
  point 6);
* `FileStream`'s open with generations: its rules are stated, not
  proven, and its algorithm is not written (section 3.7);
* whether a file system shows a truncated file's own bytes again
  (section 3.7): taken from 035-02's finding for deleted files, not
  tested;
* the cost of the record's check and of the longer walk: no timing
  run;
* whether a storage failure that is not an append's (a failed read)
  can still flush the buffer at the close, as one reading found
  possible; examined in 036-02 (2026-12-07): a failed read that the
  stream does not record as its own failure flushes the buffer; no
  written contract covers it; options there;
* stage 2 as a whole.


## Log

2026-11-30. Created at Frans's request: a proposal of one way forward
with storage units (035-05), from a study of the code by five agents
and the readings 035-04 and 035-06 to 035-09; corrected after three
independent reviews (section 12). Nothing decided.

2026-12-07. Frans chose stage 1: this proposal's choice in each of the
decisions 1 to 8 (section 10), built on a branch. Decision 1, the atom
in the bytes, is seen again after stage 1, and a unit marked in the
stream is left open; decision 4 replaces N1 of 2026-11-28 (031-07)
with N4. 035-11 (the design) and 035-12 (the build's record) begun.
