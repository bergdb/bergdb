036-02. Decide: whether a failed read may still write the write buffer
======================================================================

Status: open: investigated; a decision for Frans (options A, B and C
below; A recommended). Kind: Decide. Frans: decision.
Created 2026-12-07 by Frans Lundberg.

What: 035-10, section 12, "Not checked", left open "whether a storage
failure that is not an append's (a failed read) can still flush the
buffer at the close, as one reading found possible". It can, and not
only at the close: a failed read of the stream writes what is in the
write buffer at once, before the call that met the failure returns
(section 1 below).

Why: after a failed append the storage writes nothing more (035-10,
section 3.2, point 5; 035-03, sentence 3; 035-06, section 3.1). The
question was whether a failed read is the same failure of the storage,
or whether bytes buffered when it fails can still reach the stream.
Bytes that reach the stream after a failure are stored although the
state that made them may rest on what failed, such as corrupt data or
a bug.

Frans: decision; the options are in section 3, each in full. Until he
chooses, option A is built on stage 1's branch as a part of 035-10's
step 4, which changes the same classes, and not on `main` (the lead,
2026-12-07); he decides when stage 1 lands, and B and C stay open to
him.

Done when: Frans's choice is in the log; for A or C, the change is made
with tests in the suites that `java/before-commit.sh` runs, it prints
`BEFORE COMMIT OK`, the probe (section 5) shows the chosen behaviour,
and the texts named in the option are changed; for B, those texts are
written.

First step: with Frans's choice, the option's change; for A, section
3's mechanism, and first the test of a read refused during a normal
close (the trap in option A).


Result
------

Investigated 2026-12-07 by an agent of lead-1207, on the branch
`036-02` of a clone of `main` at `016770ff`, by reading the code and
with the probe of section 5. No Java code was changed.

### 1. What a failed read does

* `StorageManager.read()` takes an `IOException` of the main stream's
  read (other than `ReadBelowFirstPosException`), or an unchecked
  exception of it, as the storage's failure, and calls
  `handleStreamException()`. That sets the storage's error and closes
  the main stream, `BufferedStream.close()`.
* `BufferedStream.close()` sets `flushAndClose` and waits until the
  consumer thread has written everything buffered to the stream
  (`while (pStart - cStart > 0 && !stop)`); then it stops the thread,
  which closes the stream. Nothing sets `stop` for a read's failure, so
  the whole buffer is written.
* So the bytes buffered when a read fails are written to the stream on
  the thread that met the failure, before its call returns. They are
  not reported durable: `computeRules()` does nothing once the error is
  set, and every waiting `sync()` throws. A later `stop()` or `close()`
  finds the stream closed already and writes nothing more.
* The comment in `StorageManager.closeInner()` names this flush ("that
  close can take long, a flush of what is buffered first"); no Javadoc
  says what it means for the stream.
* With `FileStream` an I/O error of a read is not written past:
  `DbFile.read()` keeps the error as the stream's failure (`ioException`),
  and `FileStream.append()` calls `checkIOException()` first, so the
  close's flush fails and the buffer is lost, as after a failed write.
  The flush reaches a `FileStream` only for a read's failure that it
  does not keep: an `EOFException` at the end of its files, an
  unchecked exception, or a failure in a layer above it. It reaches
  `MemoryStream`, and any other provider that the Core API's
  `DbBuilder.stream()` is given, for every failed read.
* A reader's failure closes the buffer beside a running writer (the
  case that `BufferedStream.append()`'s comment names, outside
  `AppendOnlyStream`'s CONCURRENCY rule 2). The writer's records that
  were in the buffer are written. A record that
  `RecoverableStream.append()` writes in parts around a meta block can
  be written in part, when the failure falls between two of its
  `StorageManager.append()` calls; the writer's next part then throws,
  and the stream ends in a torn record, which a start recovers as after
  a crash. This was found by reading; the probe's 30 runs beside a
  writer did not show it.
* In every case the stream stays a prefix of the bytes appended, so a
  restart works (every restart in the probe did).

### 2. The neighbours

* **A failed append, flush or force: nothing more is written.**
  `BufferedStream.stopAfterFailure()` sets `stop` before it tells the
  listener, and both the consumer's loop and `close()`'s wait end on
  it, so `handleStreamException()`'s close writes nothing. `FileStream`
  also refuses every call after a failed write or force. Probe:
  `APPEND_IO`, 0 bytes after the failure, and the restart lacks the
  buffered transaction. Tested before: `DbTesterFailure`'s
  `testAppendErrorInStore` and `testSyncFails`,
  `FileStreamPowerLossTester.testFailedForce`.
* **A failed sync.** `StorageManager.sync()` throws once the storage
  has failed, at once for a sync that waits (`setError()` wakes it). An
  interrupted sync fails nothing (005-46). An `Error` in a sync fails
  the database but not the storage (019-10), as below.
* **A failed cut.** In the storage thread (a pending cut,
  `BufferedStream.flushToStream()`) it stops the buffer as a failed
  flush does. In the writer (`Reclaim.pretruncate()`,
  `StorageManager.pretruncate()`) it fails the database but not the
  storage: `StorageManager.pretruncate()` does not call
  `handleStreamException()`, so `close()` then writes the buffer.
  `FileStream`'s cuts fail in its own thread and the stream refuses
  appends after them.
* **A failed length query: none while the database runs.** A
  provider's `getLength()` is called once, by `BufferedStream`'s
  constructor at the start; after that the storage counts its own
  lengths (`StorageManager.streamLength`, `BufferedStream`'s
  `streamLength` and `totalLength`). An exception there fails the start
  before anything is written. `getFirstPos()` is called after each cut
  (`BufferedStream.cutStream()`): its failure is the cut's, above.
* **The database's own failures, with the storage working:** an `Error`
  in a read or a sync, corrupt data (`StreamChecksumException`,
  `StreamFormatException`), an exception after a transaction's go
  point. The storage goes on, and `stop()` and `close()` write the
  buffer, as their Javadoc says ("every transaction that has returned
  is written"). A transaction that runs when another thread fails the
  database ends as it would (`Db.failOnStorage()`), its record
  appended. Probe: `READ_ERROR` and `READ_CORRUPT`, the buffer written
  at `close()`, and the restart has the buffered transaction.

### 3. The texts, and the options

What the texts say today:

* `Db`'s and the Pub API's "Errors": "a failed database does no more
  work", "nothing more is appended" (the Pub API: "written"), "stop()
  and close() still work", and the next start recovers "as after a
  crash: a failed transaction is there if it was written before the
  failure, and otherwise not".
* `AppendOnlyStream`: nothing on what follows a failure. 035-10's
  provider's contract, point 5, and 035-03's sentence 3 speak of a
  failed append and a failed force only.
* So "nothing more is written" fits today's code if it means that no
  transaction after the failure writes, and the bytes that were
  buffered before it are written unless the storage failed on a write.
  It does not fit a reading in which nothing reaches the stream after
  a failure. Neither reading is written down, and the code differs by
  provider (section 1).

The options:

* **A. A failure of the storage ends all writing, a read's too
  (recommended).** When the storage fails, on a write (an append, a
  flush with its force, the storage thread's cut) or on a read (each
  read failure that `StorageManager.read()` takes as the storage's),
  the write buffer writes nothing more: what is buffered is dropped,
  as after a failed flush today. The mechanism: a read's failure stops
  the `BufferedStream` before it is closed, as `stopAfterFailure()`
  does for a flush, in `StorageManager.read()` or
  `BufferedStream.read()`. The trap: a read
  that is refused because a close has begun must not stop it. Today
  such a read reaches `handleStreamException()` too (a variant of
  015-17's interleaving: a read passes `StorageManager.read()`'s check
  before the close sets the storage's error, and then meets
  `BufferedStream.read()`'s "Cannot read from the failed stream", as
  `BufferedStream.close()` has set its `exception` and waits for its
  flush); a stop there would end the close's flush, and a normal close
  would lose transactions that had returned. A one-line trial,
  `mainStream.stop()` in `handleStreamException()` before its close,
  made the probe show 0 bytes after `READ_IO` and `READ_UNCHECKED`
  and the buffered transaction absent after the restart; it falls into
  that trap and is not the change. Tests in `DbTesterFailure`: a
  failed read (`IOException`, unchecked, `EOFException`) with bytes
  buffered writes nothing, also beside a writer; a read during a
  normal close leaves the close's flush whole. Texts: `StorageManager`
  (`read()`, `hasFailed()`, `closeInner()`'s comment), `Db`'s and the
  Pub API's "Errors" (at a failure of the storage, what is buffered is
  lost; the transactions that a `sync()` returned for are safe),
  035-10's point 5 (an append or a read that fails), and 027 when it is
  written. For
  users: after a failed read, the transactions that returned since the
  last `sync()` are lost, as at a crash at the failure; today they are
  written. With `FileStream` that changes only an `EOFException` or an
  unchecked exception of a read, that is corrupt data or a bug: an I/O
  error loses them already. The database's own failures are unchanged:
  `close()` writes the buffer. Reasons: the storage's failure becomes
  one state with one rule, whatever the call and the provider; it is
  035-10's direction, and stage 1's texts (step 1) can state it; the
  change is small and local. Cost: a few lines in the storage layer,
  about three tests, `before-commit.sh`. It touches `BufferedStream`
  and `StorageManager`, which stage 1's step 4 changes too (the buffer
  and the durable length), in other methods: best made on `main` before
  step 4, or as a part of it.
* **B. Keep today's behaviour, and write it down.** A failed read
  fails the storage and the database; what was buffered before it is
  written at once, on the thread that met the failure, and nothing
  after it; a failed write (append, flush, force, cut) writes nothing
  more; `FileStream` refuses every call after an I/O error of its own,
  so there the buffer is lost. Texts: `StorageManager.read()`'s
  Javadoc, `Db`'s and the Pub API's "Errors" ("nothing more is
  written": no transaction after the failure writes; what was buffered
  is written unless the storage failed on a write), and 035-10's
  point 5 (a provider can get the close's appends after a failed read).
  No code. Reasons for: every buffered record is whole and was made
  from a state that the failed read did not change (a load that fails
  registers nothing, `Db.failOnStorage()`), so writing it keeps more
  transactions, and the stream stays a prefix of the bytes appended;
  `close()` does the same after the database's own failures. Against:
  the failed storage is not one state, as it depends on the provider and
  the call; an `EOFException` or an unchecked exception of a read means
  corrupt data or a bug (`StorageManager.read()`'s Javadoc), and the
  records in the buffer may then be wrong.
* **C. Any failure of the database ends all writing.** At the first
  failure, of the storage or of the database (an `Error`, corrupt data,
  an exception after a go point), the buffer is dropped; `stop()` and
  `close()` of a failed database write nothing, and a transaction that
  runs when another thread's failure comes appends nothing more. The
  next start recovers the stream as at a crash at the failure. Texts:
  `Db`'s and the Pub API's "Errors", `stop()` and `close()` ("every
  transaction that has returned is written" then holds for a database
  that has not failed), `StorageManager`. Reasons for: one rule, which
  is "nothing more is written" and "as after a crash" read strictly;
  records built from a state that a bug or corrupt data made are not
  stored. Against: the transactions that returned are lost after any
  `Error`, also one in an unrelated thread (with
  `-XX:+ExitOnOutOfMemoryError`, BergDB's advice, they are lost
  anyway); a larger change, in `Db`'s close paths and in tests that sync
  or close after a failure (`DbTesterFailure`'s corrupt-node tests sync
  after it); about a day.

The recommendation is A: the question is what the storage does once it
has failed, A answers it with one rule for every call and provider, and
it costs only the transactions that returned since the last `sync()`,
which a failed write loses today. C reaches the database's own failures,
a larger change to documented and tested behaviour, and can be chosen
later on its own.

### 4. Since when, and what a user could have seen

* Since the repository's first commit, 2013-06-06 (`1f4d0b6e`, then
  `KissDB/src/kissdb/storage/`): `StorageManager.read()` closed the
  stream at an `IOException`, and `BufferedStream.close()` wrote the
  buffer first. So in every release, 2013.1 to 2026.6, and on `main`;
  `StorageManager` and `BufferedStream` differ between 2026.6 and
  `016770ff` only by `checkLeftovers()` (028-66). An unchecked exception
  of a read takes the same path since 019-10 (2026-11-06).
  `FileStream`'s keeping of a read's I/O error as its failure is in the
  2017 code (`0257e0ba`).
* What a user could have seen: no wrong value and no failed restart.
  After a failed read that the stream does not keep as its own failure
  (with `FileStream`: an `EOFException` or an unchecked exception of a
  read, or a failure in a layer above it; with another provider: any),
  the transactions that had returned but were not synced are in the
  database after a restart. After a failed write, or a `FileStream`
  I/O error of a read, they are not. No report of either is known.

### 5. The probe

[FlushAfterFailedRead.java](FlushAfterFailedRead.java), test code in
the package `bergdb.core`, outside `java/` (its Javadoc says how to
run it). A database with a write buffer of 1 MB and a buffer time of 1
hour, eviction at every chance; 2,000 keys put and synced, one more put
that stays in the buffer (2,512 bytes), then a get whose read fails, or
a sync whose flush fails. Run on F53 at `016770ff`, 2026-12-07:

* `READ_IO`, `READ_UNCHECKED` (a `MemoryStream` under a test stream):
  the get throws `DbFailedException` (`StreamIoException`), the storage
  has failed, and the stream takes the 2,512 bytes, from the
  `BufferedStream` consumer, before the get returns; `close()`
  returns normally; the restart has the buffered key. The same with
  `stop()`.
* `READ_ERROR` (an `Error`), `READ_CORRUPT` (a checksum error): the
  database fails, the storage does not; the 2,512 bytes are written at
  `close()`; the restart has the key.
* `APPEND_IO` (the flush of a sync fails): 0 bytes after the failure;
  the restart lacks the key.
* `FileStream`, the device fails the read (`FileStreamIo`'s read
  channel throws): 0 bytes reach the files; the restart lacks the key.
  An `IOException` or an unchecked exception in a layer above
  `FileStream`: the 2,512 bytes reach the files; the restart has the
  key.
* A get that fails beside a writer of 90 KB records (buffer time 50
  ms), 30 runs: in 25 the stream took bytes after the failure, at most
  454,520; every restart started.


Log
---

2026-12-07. Registered by lead-1207 from 035-10, section 12, and
investigated by an agent of lead-1207: a failed read writes the write
buffer at once, except with `FileStream`'s own I/O errors; not against
a written contract, as none says what a failed read means for the
buffer. Options A, B and C for Frans, A recommended.

2026-12-07. The lead's default until Frans chooses: option A is built
on stage 1's branch (035-12) as a part of 035-10's step 4, which
changes `BufferedStream` and `StorageManager` too; nothing of it on
`main`. Frans decides at stage 1's landing; B and C remain open to him.
