# 035-05. Storage units: a concept for the storage contract

Created 2026-11-30 by Frans Lundberg. Status: open.

A concept for the storage model (035-03), written down at Frans's
request on 2026-11-30, after 035-04: the stream is appended in
**storage units**, each one or more whole transactions, each forced
before its append returns. Section 1 is the concept as Frans stated it.
The rest is what follows from it, what it changes against the code on
`main` at `203ba91d` (read, not run), and what is open. Nothing here is
decided: the concept is a candidate for 035-03's review, with 028-77
and 028-78. The name "storage unit" is a working name.


## 1. The concept

Frans, 2026-11-30:

* **A storage unit** is what the database appends to its storage in
  one append. It holds one or more whole transactions, never a part of
  one.
* **Every unit is forced.** An append writes the unit and forces it,
  and returns after the force. There is no append without a force.
* **A unit whose append has returned is durable and correct**: its
  bytes are assumed to stay as written. This is the assumption that the
  database makes of its storage.
* **If an append fails, the database stops.** It does not append again.
* **Two levels of commit.** A transaction is committed logically when
  its writer finishes: atomic, isolated, visible to later
  transactions. It is durable when the unit that holds it is forced. A
  unit holds from one to thousands of transactions; an application
  that must know that a write is durable waits for its unit, up to
  about 50 ms, while the database goes on with later transactions.
* **The unit is the atom of durability.** After a crash a unit is in
  the stream whole or not at all. The transactions of a unit that was
  not written whole are dropped, also those whose bytes reached the
  storage.
* **The trade.** A crash keeps fewer of the transactions that nobody
  waited for; in exchange, what the stream holds after a crash is
  known to be whole.
* **Order of the work.** The interface between the database and its
  storage is settled first. Replication and encryption are considered
  with it, not after it. How a storage lays units out in files comes
  after.


## 2. Two contracts, in layers

The concept separates what the file system promises from what the
database is promised.

* **The lower contract, of the file system to a file storage.** Bytes
  that a force has covered, when the force has returned, stay as
  written; so does a file's name once its directory is forced. Nothing
  is assumed of the bytes after the last returned force: they may be a
  prefix, zeros, another file's bytes, or anything else (035-01,
  035-02; 035-04, section 3.9: the paper's default model). Three
  assumptions go with it:
  * a write does not change bytes outside its range, also when a crash
    interrupts it. An append that starts inside a block rewrites a
    block that holds forced bytes;
  * a crash does not leave a file longer than the append asked for
    (035-03, section 2.3; 035-04, section 3.9);
  * a force that fails is reported as failed.
* **The upper contract, of a storage to the database.** After a crash
  the stream is a prefix of the units appended, and holds every unit
  whose append returned. Its last unit may be one whose append had not
  returned, if its bytes are whole.
* **Between them** something must turn the first into the second: a
  check of each unit, and a start that leaves out a unit that fails
  it. Whether the storage or the database does this is not decided
  (section 10, question 1).

The upper contract is 014-01's prefix interruption (section 7) with
units in place of bytes. As a unit holds whole transactions, the
database's model of a crash becomes: the last transactions may be
missing, and no transaction is there in part.

The lower contract is checked by environment, not by file system: the
environments where it is verified that a force reaches the disk
(`F_FULLFSYNC` on macOS, `fsync` on Linux; 011-07; 035-04, section
3.7). A device that ignores a flush, and damage of forced bytes, stay
outside it (R6 of 010-04).


## 3. The interface, a draft

`AppendOnlyStream` has six methods today: `getLength`, `getFirstPos`,
`read`, `append`, `pretruncate`, `close`. The draft keeps them and
changes what `append` promises.

1. `append(unit)` returns when the unit is durable. One append at a
   time.
2. After a crash the stream is a prefix of the units appended, with
   every unit whose append returned (the upper contract).
3. The storage states the largest unit it takes. The database's record
   limit follows from it (section 7).
4. A failed append means that the storage has failed: the database
   stops and does not append again.
5. `read`, `getLength`, `getFirstPos`, `pretruncate` and `close` as
   today. After an open, `getLength()` is the end of the last whole
   unit, so the durable length is the stream's length; rule D1 and
   `Db.getDurableLength()` (035-03, section 2.2) then say the same as
   `getLength()`.

A storage that replicates is one implementation of this interface
(Frans, 2026-11-30): its `append` returns when its policy is met, the
local force alone or the replica's acknowledgement as well (section 8).


## 4. What a crash leaves, and what a start does

* **At most one unit is not whole.** Appends are made one at a time
  and each is forced before the next begins, so the bytes after the
  last returned force are at most one unit.
* **The stream is the longest prefix of whole units.** A start finds
  the last whole unit; what follows it is not part of the stream.
* **Automatic or by hand.** A tail of at most the largest unit that
  fails its check is what a crash leaves, and a start removes it
  itself. A longer failing tail means that forced bytes are damaged or
  lost: the start refuses, writes nothing, and names the position, as
  today's refusal does (028-67, C1). A tool that cuts a stream at a
  position, keeping the bytes it cuts, is for that case (035-03,
  section 2.4).
* **How the tail is removed** is 028-77's question, unchanged: a cut
  of the last file, or a new file at the cut's position with no
  truncation (035-03, section 2.6, (D)).
* **A start repairs nothing by appending.** Today's recovery completes
  a cut record and a cut meta block with a fill (027-03, section 7:
  the cut record, the completion, the writes held). With whole units
  there is no cut record, so these rules and the failed record (last
  byte 0) go. The zero tail of 028-60 is one case of a tail that fails
  its check.
* **What is lost.** Against today, the whole transactions in the
  written part of a torn append. No `sync()` had returned for them.


## 5. What changes against today

What the code has (035-03, section 2.2; 035-04, sections 3.3 and 4.1):

* The write buffer (`BufferedStream`, in `bergdb.storage`) collects
  the database's appends and writes them as one append when a quarter
  of the largest buffer is filled (2.5 MB of 10 MB), when a `sync()`
  waits, or after 50 ms; it writes at most half the buffer at a time.
  `FileStream` forces each append before it returns. So the append is
  already the unit of force.
* An append's ends are the buffer's, not the records': a record larger
  than what one flush writes is spread over several appends.
* Forcing can be turned off in the Core API (`FileStream(dir,
  false)`); the Pub API always forces.

What the concept changes:

* **The unit is marked in the stream**, with its length and a check,
  and ends where a transaction ends.
* **The buffering moves to the database**, which knows where a
  transaction ends and what the last record of a unit is. The stream
  under it takes whole units.
* **Forcing off is removed.** With it go the holes that recovery does
  not handle (035-04, section 5, question 7). The measured speed of
  the Pub API is with forcing on, and the number of forces does not
  change: a unit is forced where an append is forced today.
* **Data moves from the record to the unit.** Of a record's header of
  32 bytes (027-03, section 8.1), these need not be in every record:
  * the check (3 bytes): the unit's check covers the database's ID,
    the position and every byte, where the header's check leaves the
    nodes out;
  * the format (1 byte): once a unit;
  * startupPos and topPos (8 and 8 bytes): a start reads them from the
    last record (027-03, section 8.1), which is the last of a unit;
  * the last byte and the padding before it: only a failed record has
    another value than 10.
  The size and the time stay in each record. The database's ID can be
  mixed into the unit's check without being stored; the node size and
  the creation's time are the same in every unit and need be stored
  once a file.
* **The stream format changes** (027-03): the unit, the record's
  header, and perhaps the meta blocks (section 6).


## 6. Stream positions

A transaction needs the positions of its nodes before it is written:
its nodes refer to each other and to nodes of earlier transactions by
position, and node IDs are given from the record's position (027-03,
section 5).

* **Today.** There is one writer. A record's position is the length
  of the stream that the database appends to, the write buffer's bytes
  included. No position waits for bytes to be on the disk.
* **The rule that keeps this simple.** A position is a function of the
  units that the database has appended. Nothing under the database
  adds bytes of a number that the database cannot compute.
* **With units.** A unit starts where the one before it ends, and that
  unit's size is final when it is handed to `append`. The database can
  build the next unit while one is forced; if that force fails, the
  database stops, and no position was given out wrongly.

Three places need care:

* **The check's bytes.** If they are in the position space, their size
  and place are fixed and they are part of the stream format, the same
  on a primary and on a replica, which must agree on positions. If
  they are private to one storage, they are outside the position
  space. This bears on question 1.
* **A unit in one file.** With files of fixed sizes, a unit that does
  not fit the rest of a file needs padding, and the database's
  positions jump at a file's end, so the database would have to know
  the files. With files that end where a unit ends there is no jump.
  `FileStream`'s files are of fixed sizes today, from 200,000 bytes to
  200 GB, each a multiple of 200,000 bytes.
* **Positions given out twice.** After a crash the next unit starts
  where the last whole unit ends, at positions that the torn unit had.
  Nothing durable refers to them. Encryption must not use one nonce
  for both (035-03, section 2.7), and a replica must not hold the torn
  unit.

**The meta blocks.** A block of 128 bytes is at every multiple of
200,000, and a record's bytes go around it: the mapping between record
bytes and positions (`RecoverableStream.getSpos`) is the one part of
positions that is not plain counting. A block gives a start the last
record before it, and holds the database's ID and the node size. A
unit's own data could hold these, and then positions would be plain
byte counts. One use is left to answer first: how a start finds the
last whole unit within the startup bound (question 3).


## 7. The unit's size and its overhead

* **The bound.** The largest unit bounds the tail that a start removes
  and the memory that a unit takes before it is forced. It is at least
  the largest record, as a unit holds whole transactions. Frans
  (2026-11-30): a much tighter limit of a record's size than today's
  is reasonable.
* **Today's limits.** The format allows a record of 2^31 − 9 bytes
  (027-03, section 8.3). A user transaction is far below it: a value
  is at most 8 MiB (`Db.MAX_VALUE_BYTES`), a transaction's keys and
  values at most 32 MiB (`Db.MAX_TRANS_BYTES`), and its record adds
  index nodes and reclaim's step. The largest record that these limits
  allow is not computed here.
* **A unit of one small transaction.** The unit's own data is about 30
  to 40 bytes (length 4, check 8 to 16, startupPos 8, topPos 8, a
  format byte), and the record gives up about 20. So such a unit is 10
  to 20 bytes more than the record is today; with 20 bytes and 10
  transactions a second, about 17 MB a day before reclaim.
* **Reclaim removes it.** The overhead belongs to a write, not to the
  live data: reclaim copies live values into later records, many a
  record, and the cut removes old units whole. The cost follows the
  rate of writes in the part of the stream that is kept.
* **The force is the cost of a small unit**, a flush of the device
  (about 6 ms on F53 for a directory's force; 035-04, section 3.12),
  as it is today for an append.
* **No padding to blocks.** Padding each unit to a block of 4 KiB
  would keep an append from rewriting a block that holds forced bytes
  (section 2), at 3.5 GB a day for 10 units a second. It is not
  proposed.


## 8. Replication and encryption

Frans (2026-11-30): both are considered with the interface.

* **Replication by units.** A replica is sent whole units and stores
  them at the same positions; it can check a unit before it stores it.
  The rule of 035-03, section 2.3, stands: a replica holds no more
  than the primary keeps. A unit sent before the primary's own force
  has returned can break it; a unit sent after it cannot.
* **Encryption.** The unit does not suit as the unit of a nonce for
  reads: a reader finds a node by its position alone and cannot find
  the unit's begin from it, and to check a whole unit for one node's
  read is too much. The three ways of 035-03, section 2.7, stand. The
  concept gives them one thing: a cut is always at a unit's begin.
* **Checks of a read.** The unit's check tells a whole unit from a
  torn one at a start, and on a replica. It does not check one node
  read years later; the node checksums do that, as today (031-07).


## 9. What the concept does not solve

* **A deleted copy of the database's own later bytes** in the tail
  (028-78): whole units of it, at their positions, pass any check of
  the bytes. To examine: a check that takes in a value that a restored
  database does not share with its deleted copy (035-03, section 2.7).
* **Forced bytes that are lost at the stream's end** look like a tail
  that was never forced (035-03, section 2.3).
* **Damage of forced bytes** is outside the contract, as today.


## 10. Open questions

1. **Who owns the check?** Not decided (Frans, 2026-11-30).
   * *The storage*: `FileStream` adds the check to each unit, and its
     open leaves out a tail that fails. The database never sees such a
     tail and has no recovery of one; a storage in memory, a replica
     or a remote store keeps the upper contract in its own way.
   * *The database*: the storage keeps the lower contract only and
     offers a cut at a position; the database's start finds the last
     whole unit.
2. **The largest unit, as a number**, and with it the record limit and
   the largest value, which users see.
3. **How does a start find the last whole unit within the startup
   bound (007)?** A walk from a file's begin is not bounded, as a file
   can be 200 GB. Candidates: meta blocks stay and name a unit's
   begin; or a unit ends with a mark that a start searches for
   backwards, within the largest unit.
4. **How is the tail removed?** A cut, or a new file (028-77).
5. **A unit in one file**, and the file layout that it asks for
   (section 6). Frans (2026-11-30): wanted if practical; a question of
   the storage's implementation, after the interface.
6. **When is a unit sent to a replica**, and what if a replica holds a
   unit that the primary lost?
7. **Encryption**: which unit has a nonce, and the positions given out
   twice (035-03, section 2.7).
8. **028-78**, as section 9 says.
9. **The unit's bytes**: its own data at its begin, its end or both;
   the check's algorithm and width; what the check takes in besides
   the bytes (the database's ID, the position).
10. **Who reads startupPos and topPos of a record that is not a
    unit's last?** And how the walks of records (a start, reclaim,
    `transactionInfo()`) step over a unit's own data. Not checked.
11. **The lower contract's three assumptions** (section 2): how each
    is verified in an environment.
12. **The Lean model's crash**: whether it becomes a prefix of
    transactions, and what that removes from the model. Not checked.
13. **The names**: of the unit, and of the two levels of commit.


## 11. What others have done

Cited from memory, not looked up for this note.

* **Group commit**: many transactions' log records written and forced
  together; a commit returns to its caller after the force.
* **Silo** (Tu et al., SOSP 2013): transactions commit in memory at
  once and become durable in epochs of about 40 ms; a result is
  released to its client when its epoch is durable.
* **PostgreSQL's asynchronous commit**: a commit returns before its
  log record is forced; a crash loses the last of them, never a part.
* **SQLite's "powersafe overwrite"**: the assumption that a write
  changes no byte outside its range at a power loss (section 2).


## Log

2026-11-30. Created at Frans's request: the concept of storage units
as he stated it (section 1), what follows from it and what is open.
Read for it: 027-03, sections 5 to 8; `AppendOnlyStream`,
`BufferedStream`, `FileStream`'s file sizes and `Db`'s limits on
`main` at `203ba91d`. Not run.
