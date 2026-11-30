# 035-09. A survey: how append-only logs tell real records from other bytes at their end

Created 2026-11-30 by Frans Lundberg. Status: open.

A survey for 035-03, at Frans's direction (2026-11-30), one of the
readings of the storage model's review after 035-04: how six systems
that keep an append-only log, and LMDB, which keeps none, tell the
records that they wrote from other bytes at the log's end after a
crash, read from each project's own documentation and source code; and
BergDB on `main` at `203ba91d`, with the same questions. Its starting
point is 035-04's central result: on every file system studied, only
the bytes that a successful force covered are kept, and what follows
the last force may be anything: nothing, zeros (035-01, seen on APFS),
random bytes, or the bytes of a deleted file, which may be a
valid-looking older copy of BergDB's own records (035-02, 028-78). So a
start must tell real records from any bytes. This is not a decision: it
recommends no option of 028-77 or 028-78, and proposes no storage
model and no change of the stream format (027-03), which is Frans's to
decide. Where the sources do not settle a question for BergDB, the
question is listed in section 5.


## 1. The question and the method

### 1.1. The question

* **Other bytes at the end.** After a crash the end of a log can hold,
  besides a prefix of what was appended: zeros within the file's
  length; random bytes; and stale bytes, the earlier contents of the
  blocks that the file got, which a system that uses its log files
  again (recycling) sees as a matter of course, and which on APFS can
  be a deleted file's (035-02). Stale bytes of the same log are the
  hard case: they were once real records of it, and every check of
  their own bytes passes.
* **The same six questions for each system**, so that they can be
  compared:
  * (a) what frames a record: length, type, checksum, which checksum,
    over which bytes;
  * (b) what binds a record to this log and this position, so that an
    old valid record of a recycled or deleted file is not taken as new:
    a value per log (a salt), a sequence number, the previous record's
    position or checksum, a log number in the record;
  * (c) what the reader does at the first record that fails: take it
    as the end, truncate the file, refuse to start, or go on past it;
    and whether it tells a torn tail from damage to a record that was
    once durable;
  * (d) whether the log file is preallocated, zero-filled or recycled,
    and how zeros at the end are read;
  * (e) what is forced and when: the commit's force, the directory's
    force for a new file;
  * (f) the faults of the scheme that the project itself documents.
* **Terms.** A *force* is the call that asks the storage to make
  written bytes durable (`fsync`, `fdatasync`, `F_FULLFSYNC`,
  `FileChannel.force`). A *torn tail* is the end of an append that a
  crash cut before its force returned. *Damage* is a change of bytes
  that a force had covered.

### 1.2. The sources

Read on 2026-11-30, from each project's repository at the tag named
(the commit and its date in parentheses) and from its web site; nothing
was run, and no copy of the sources is kept in the repository. Code is
cited by file and function; documents by URL or by their file in the
tag, and section.

* **SQLite 3.54.1** (tag `version-3.54.1`, `57520227`, 2026-10-16):
  `src/wal.c`, `src/pager.c`, `src/os_unix.c`. Documents, with the date
  each page gives as its last update: "Database File Format",
  sections 3 and 4, <https://www.sqlite.org/fileformat2.html>
  (2025-12-25); "Atomic Commit In SQLite",
  <https://www.sqlite.org/atomiccommit.html> (2026-04-21); "How To
  Corrupt An SQLite Database File",
  <https://www.sqlite.org/howtocorrupt.html> (2026-04-13); "Powersafe
  Overwrite", <https://www.sqlite.org/psow.html> (2025-05-31); "Pragma
  statements", <https://www.sqlite.org/pragma.html> (2026-11-18).
* **LevelDB**, branch `main` (`29465588`, 2026-11-12):
  `doc/log_format.md`, `db/log_format.h`, `db/log_reader.cc`,
  `db/log_writer.cc`, `db/db_impl.cc`, `util/env_posix.cc`,
  `util/crc32c.h`, `include/leveldb/options.h`.
* **RocksDB 11.13.2** (tag `v11.13.2`, `17b624b5`, 2026-10-28):
  `db/log_format.h`, `db/log_reader.h`, `db/log_reader.cc`,
  `db/log_writer.cc`, `db/db_impl/db_impl_open.cc`,
  `include/rocksdb/options.h`. The project's wiki (its repository at
  `98273e83`): "Write Ahead Log File Format",
  <https://github.com/facebook/rocksdb/wiki/Write-Ahead-Log-File-Format>,
  and "WAL Recovery Modes",
  <https://github.com/facebook/rocksdb/wiki/WAL-Recovery-Modes>.
* **PostgreSQL 19.0** (tag `REL_19_0`, `5c839a2a`, 2026-11-16):
  `src/include/access/xlogrecord.h`,
  `src/include/access/xlog_internal.h`,
  `src/backend/access/transam/xlogreader.c`, `xlogrecovery.c` and
  `xlog.c`, `src/backend/storage/file/fd.c`; the documentation's
  sources in the same tag, `doc/src/sgml/wal.sgml` (the chapter
  "Reliability and the Write-Ahead Log") and `doc/src/sgml/config.sgml`
  (the server's settings).
* **Kafka 4.4.0** (tag `4.4.0`, `1156b275`, 2026-10-06): in
  `storage/src/main/java/org/apache/kafka/storage/internals/`,
  `log/LogSegment.java`, `log/LogLoader.java`, `log/LocalLog.java`,
  `log/OffsetIndex.java`, `log/LogConfig.java` and
  `checkpoint/CleanShutdownFileHandler.java`; in
  `clients/src/main/java/org/apache/kafka/common/`,
  `record/internal/DefaultRecordBatch.java`,
  `record/internal/FileLogInputStream.java`,
  `record/internal/FileRecords.java` and `config/TopicConfig.java`;
  `server-common/.../server/config/ServerLogConfigs.java`; the
  documentation's sources in the tag, `docs/implementation/log.md` and
  `docs/design/design.md`.
* **LMDB 0.9.36** (tag `LMDB_0.9.36`, `028f61b6`, 2026-08-06):
  `libraries/liblmdb/mdb.c` and `lmdb.h`.
* **etcd 3.7.4** (tag `v3.7.4`, `2e8a5c99`, 2026-11-18): in
  `server/storage/wal/`, `wal.go`, `decoder.go`, `encoder.go`,
  `repair.go`, `doc.go`, `file_pipeline.go` and `walpb/record.go`;
  `server/etcdserver/bootstrap.go`. Taken because it has two
  mechanisms that the others lack: a test that tells a torn record from
  damage, and a checksum chained across files.
* **Secondary sources**: none. Pillai et al., OSDI 2014, is cited
  through 035-04 where it studied these systems.

What was not read is named where it matters, in the subsection of the
system.


## 2. The systems

### 2.1. SQLite

SQLite has two logs: the rollback journal, the default, which holds the
pages' old contents, and the write-ahead log (WAL, since 3.7.0), which
holds their new contents. The WAL comes first here; the journal
briefly, as it has a mechanism of its own.

* **(a) Framing.** The WAL is a 32-byte header and then frames
  (fileformat2.html, 4.1; `wal.c`, the comment at its top). The header
  holds a magic number, the format version, the page size, a checkpoint
  sequence number, two salts and a checksum of its first 24 bytes. A
  frame is a 24-byte frame header and one page: the page number; for a
  commit frame the database's size in pages after the commit, else
  zero; the two salts copied from the header; and two checksum words.
  Frames have no length field: every frame is the page size plus 24
  bytes. A transaction commits with the frame that holds a size. The
  checksum is not a CRC: two 32-bit sums with Fibonacci weights over
  32-bit words (fileformat2.html, 4.2), and it is *cumulative*: "computed
  consecutively on the first 24 bytes of the WAL header and the first 8
  bytes and the content of all frames up to and including the current
  frame" (4.1). The salts are not summed in a frame's own bytes, but
  the chain begins with the header's checksum, which covers them.
* **(b) Binding.** Two mechanisms, both stated for this purpose:
  "Checksums and counters attached to each frame are used to determine
  which frames within the WAL are valid and which are leftovers from
  prior checkpoints" (4.1).
  * The salts are a value per use of the file: a frame is valid only if
    its salts are the header's (`walDecodeFrame()`). The first header
    gets 8 random bytes (`walFrames()`, `sqlite3_randomness`); at each
    reset, when the WAL is written again from its start after a
    checkpoint, salt-1 is incremented and salt-2 drawn at random
    (`walRestartLog()`): "These changes to the salts invalidate old
    frames in the WAL that have already been checkpointed but not yet
    overwritten" (4.4).
  * The cumulative checksum chains every frame to the header and to all
    frames before it, so a frame is valid only after its own
    predecessors. Nothing in a frame names its offset: its place is
    given by the chain.
* **(c) The first frame that fails.** `walIndexRecover()` reads the
  frames from the first, and stops at the first that `walDecodeFrame()`
  rejects: other salts, page number 0, or a checksum that differs. The
  WAL then ends at the last commit frame before it (`mxFrame`); valid
  frames after the last commit frame are not taken. A header whose
  magic number or checksum fails makes the whole WAL empty; another
  format version refuses the open (`SQLITE_CANTOPEN`). Nothing is
  truncated: the next transaction writes its frames from `mxFrame + 1`
  on, over whatever is there (`walFrames()`). The recovery reports no
  error, only a notice of the frames it recovered
  (`SQLITE_NOTICE_RECOVER_WAL`). A torn tail and a damaged frame are
  not told apart: by the rule of 4.1, one frame that fails makes every
  later frame fail, so the WAL ends at a damaged frame as at a torn
  one, and the transactions after it are dropped.
* **(d) Preallocation, recycling, zeros.** The WAL file is used again:
  "the WAL can fill up with frames and then be checkpointed and then
  new frames can overwrite the old ones" (4.1); it "can optionally be
  truncated on a reset, but it need not be" (4.4; `journal_size_limit`,
  `walLimitSize()`). It is not preallocated. A frame of zeros fails on
  its page number, 0, and its salts. With `synchronous=FULL` and a
  device that does not claim powersafe overwrite, a commit repeats its
  last frame up to the next sector boundary before the sync
  (`walFrames()`, `padToSectorBoundary`), as SQLite has padded its
  journals "so that subsequent appends to that journal cannot damage
  prior records" (psow.html).
* **(e) Forces.** With `synchronous=FULL` the WAL is synced after each
  commit; with `NORMAL` only before a checkpoint and when the WAL
  begins to be used again, and "A transaction committed in WAL mode with
  synchronous=NORMAL might roll back following a power loss or system
  crash" (pragma.html, "synchronous"; it names FULL the default for a
  rollback journal; the default in WAL mode was not checked in the
  source). The header written at a reset is synced before any frame,
  "Otherwise an out-of-order write following a WAL restart could result
  in database corruption" (`walFrames()`, citing the project's ticket
  ff5be73dee), unless the device claims sequential writes. A newly
  created journal or WAL file has its directory synced once, at the
  file's first sync, and an error of that sync is ignored
  (`os_unix.c`, `unixSync()`, `UNIXFILE_DIRSYNC`). On macOS
  `F_FULLFSYNC` is used only with `PRAGMA fullfsync`, off by default
  (pragma.html).
* **(f) Faults the project documents.**
  * Its model of a crash assumes "that the file size is updated before
    the file content", so that a file that grew can hold garbage, and
    handles it; that a sector write is "linear", changing its first or
    last bytes if any; that a force works as advertised; and that a
    delete is atomic: a partly deleted file "will likely" corrupt the
    database (atomiccommit.html, sections 2 and 9.3).
  * Drives that do not honour a sync: "In WAL mode, the only time that
    a failed sync operation can cause database corruption is during a
    checkpoint operation. A sync failure during a COMMIT might result in
    loss of durability but not in a corrupt database file"
    (howtocorrupt.html, 3.1).
  * A hot journal deleted or renamed after a crash, or a journal or WAL
    paired with another database's file, corrupts the database
    (howtocorrupt.html, 1.3 and 1.4).
  * Garbage that the operating system or the disk writes into the
    files cannot be defended against, and SQLite "does not add any
    redundancy to the database file for the purpose of detecting
    corruption" (atomiccommit.html, 2 and 9.4).
* **The rollback journal.** A header (an 8-byte magic string, a page
  count, a random nonce, the database's size, the sector size and the
  page size) padded to a sector, then page records: a page number, the
  page's old content and a checksum, the nonce plus every 200th byte of
  the page (fileformat2.html, 3). The nonce is drawn for each
  transaction: "A different random nonce is used each time a
  transaction is started in order to minimize the risk that unwritten
  sectors might by chance contain data from the same page that was a
  part of prior journals" (3); `writeJournalHdr()`'s comment names the
  danger, old records "mistaken for records written by the current
  transaction and rolled back into the database file". Playback stops
  at the first record whose page number is not allowed or whose
  checksum fails, and at a short read (`pager_playback_one_page()`,
  `SQLITE_DONE`; `pager_playback()`). The page count in the header
  stays 0 until the journal is synced, and is then written and synced
  again: a journal with garbage after a crash rolls back nothing
  (atomiccommit.html, 6.2). The checksum samples the page "for
  performance reasons" (fileformat2.html, 3).

### 2.2. LevelDB

* **(a) Framing.** The log is a sequence of 32 kB blocks; a record is a
  checksum, a length of 2 bytes, a type and the data, and never starts
  in a block's last six bytes, which are a trailer of zeros
  (`doc/log_format.md`). A user's record longer than the rest of a
  block is split into fragments of the types FIRST, MIDDLE and LAST; a
  whole one is FULL. The checksum is CRC-32C of the type and the data,
  masked before it is stored (`log_writer.cc`, `EmitPhysicalRecord()`;
  `crc32c.h`, `Mask()`: "it is problematic to compute the CRC of a
  string that contains embedded CRCs"). The length is not covered. The
  data, a write batch, holds a sequence number, which the framing does
  not read.
* **(b) Binding.** None in the framing: no log number, no position, no
  link to the record before. Each log is a new file with a new number
  (`db_impl.cc`, `NewWritableFile(LogFileName(...))`), opened with
  `O_TRUNC` (`env_posix.cc`); LevelDB does not use a log file again.
  The block structure keeps a reader in step: "We do not need any
  heuristics for resyncing - just go to next block boundary and scan.
  ... we do not get confused when part of the contents of one log file
  are embedded as a record inside another log file"
  (`doc/log_format.md`). `RecoverLogFile()` keeps the largest sequence
  number it sees; no check that the numbers follow each other was found
  in the code read.
* **(c) The first record that fails** (`log_reader.cc`,
  `ReadPhysicalRecord()`):
  * at the end of the file, a header cut short or a length that passes
    the end is the end, with no error: "assume the writer died in the
    middle of writing the record";
  * a checksum that fails drops the rest of the block, "since 'length'
    itself may have been corrupted and if we trust it, we could find
    some fragment of a real log record that just happens to look like a
    valid log record", and reports a corruption; reading goes on with
    the next block;
  * a header of type 0 and length 0 drops the rest of the block with no
    report (below, (d)).
  `RecoverLogFile()` logs each drop ("dropping N bytes"). With
  `paranoid_checks` false, the default, the error is ignored and the
  replay goes on after the dropped bytes; with it true the replay stops
  and the open fails. A torn tail is told from damage only by its
  place: a short record at the end of the file is taken as torn; a
  checksum that fails anywhere is reported as a corruption and, by
  default, passed over.
* **(d) Preallocation, recycling, zeros.** No preallocation in the
  POSIX writer read; the reader skips a zero header "since such records
  are produced by the mmap based writing code in env_posix.cc that
  preallocates file regions". Log files are not recycled. With
  `reuse_logs` ("EXPERIMENTAL", default false) the open goes on
  appending to the last log.
* **(e) Forces.** `WriteOptions.sync`, default false: with it the log
  is synced after the write (`DBImpl::Write()`, `logfile_->Sync()`);
  "if the machine crashes, some recent writes may be lost", but not if
  only the process crashes (`options.h`). The sync is `F_FULLFSYNC` on
  macOS where it succeeds, else `fdatasync` or `fsync` (`env_posix.cc`,
  `SyncFd()`). The directory is synced when a MANIFEST file is synced
  (`SyncDirIfManifest()`), not when a log file is.
* **(f) Faults documented.** `paranoid_checks`: "a corruption of one DB
  entry may cause a large number of entries to become unreadable or for
  the entire DB to become unopenable" (`options.h`), which is why it is
  off. Pillai et al. found that LevelDB 1.15 needs appends to be
  content-atomic, and that garbage in its log gave a user an error on a
  key that should not exist (035-04, sections 3.1 and 3.10).

### 2.3. RocksDB

* **(a) Framing.** LevelDB's records ("legacy") and a second,
  *recyclable* format (`db/log_format.h`; wiki, "Write Ahead Log File
  Format"): a header of 11 bytes, the checksum, the length, the type
  and a log number of 4 bytes, with the types 5 to 8 for FULL, FIRST,
  MIDDLE and LAST. More types carry the compression, timestamp sizes
  and a predecessor's description; a type with bit 7 set "will be
  ignored" if unknown. The checksum is CRC-32C of the type, the log
  number in the recyclable format, and the data, masked
  (`log_writer.cc`, `EmitPhysicalRecord()`; the reader checks the
  same bytes); the length is not covered. The wiki says "CRC = 32bit
  hash computed over the payload".
* **(b) Binding.** The recyclable format puts the log's number in each
  record, "so that we can distinguish between records written by the
  most recent log writer vs a previous one" (wiki). Only its low 32
  bits: "we will fail to detect an old record if we recycled a log from
  ~4 billion logs ago, but that is effectively impossible"
  (`EmitPhysicalRecord()`). A recyclable record whose number is not the
  log's is an *old record* (`ReadPhysicalRecord()`, `kOldRecord`, read
  before the checksum), and a log that began with a legacy record and
  then holds a recyclable one is bad ("A recycled log should have
  started with a recycled record"). Across files, two options, both
  off by default: `track_and_verify_wals` ("EXPERIMENTAL": each new WAL
  records its predecessor's number, size and last sequence number,
  checked at recovery, `UpdatePredecessorWALInfo()`), and
  `track_and_verify_wals_in_manifest` (the sizes of synced, closed WALs
  in the MANIFEST; "only syncing closed WALs are tracked").
* **(c) The first record that fails.** Four recovery modes
  (`options.h`, `WALRecoveryMode`; wiki, "WAL Recovery Modes"):
  * `kTolerateCorruptedTailRecords`: tolerates "the last record in any
    log to be incomplete" and "Zeroed bytes from preallocation";
    "in case a corruption is detected during recovery, this mode will
    refuse to open the DB" (`options.h`). The wiki says instead that it
    "ignores any error discovered at the tail of the log", and that the
    mode "cannot differentiate between corruption at the tail of the log
    and incomplete write".
  * `kAbsoluteConsistency`: any error refuses the open.
  * `kPointInTimeRecovery`, the default since 6.6 (wiki): the replay
    stops at the first corruption and the database opens at that point
    (`HandleNonOkStatusOrOldLogRecord()`); an I/O error still fails it
    ("This likely mean loss of synced WAL"). After the stop, a record of
    a later WAL is replayed again only if its sequence number is the
    next one expected: "if sequence id of log files are consecutive, we
    continue recovery despite corruption"
    (`MaybeReviseStopReplayForCorruption()`); and the open fails if a
    column family's files hold data from beyond the point of corruption
    (`MaybeHandleStopReplayForCorruptionForInconsistency()`).
  * `kSkipAnyCorruptedRecords`: every error is passed over.
  An old record ends the log in every mode but
  `kSkipAnyCorruptedRecords`
  (`Reader::ReadRecord()`, `kOldRecord`: "Treat a record from a previous
  instance of the log as EOF"). A torn tail and damage are told apart
  by no mode; each mode is a policy for both, as the comment in
  `SanitizeOptions()` says (below).
* **(d) Preallocation, recycling, zeros.** `recycle_log_file_num`,
  default 0: "reuse previously written WAL files for new WALs,
  overwriting the old data ... This is more efficient because the
  blocks are already allocated and fdatasync does not need to update
  the inode after each write" (`options.h`). `SanitizeOptions()`
  (`db_impl_open.cc`) turns it off under `kTolerateCorruptedTailRecords`
  and `kAbsoluteConsistency`. Its comment gives the reasons: the first
  mode "must fail upon encountering any such corrupt record, as it
  cannot differentiate between this and a real corruption, which would
  cause committed updates to be truncated"; `kPointInTimeRecovery` and
  `kAbsoluteConsistency` are incompatible "temporarily due to a bug
  found introducing a hole in the recovered data". The condition in the
  code names `kTolerateCorruptedTailRecords` and `kAbsoluteConsistency`
  only, so a nonzero `recycle_log_file_num` is kept under
  `kPointInTimeRecovery`, the default, and `kSkipAnyCorruptedRecords`.
  A zero header is skipped as in LevelDB. RocksDB's preallocation of WAL
  files was not read.
* **(e) Forces.** `WriteOptions.sync`, default false: a write with it
  "has similar crash semantics to a write() system call followed by
  fdatasync()" (`options.h`). Whether a new WAL's directory is synced
  was not found in the files read.
* **(f) Faults documented.** The comments above: the mode that cannot
  tell a torn tail from damage, the bug that made a hole with recycling,
  the 32-bit log number; `kPointInTimeRecovery` is meant for "systems
  that have disk controller cache like hard disk, SSD without super
  capacitor that store related data" (`options.h`).

### 2.4. PostgreSQL

* **(a) Framing.** A record begins with a header of 24 bytes
  (`xlogrecord.h`, `XLogRecord`): its total length `xl_tot_len`, the
  transaction ID, `xl_prev` (the position of the record before), flag
  bits, the resource manager's ID, two bytes of padding and `xl_crc`.
  The CRC is CRC-32C of the record's data and then of its header up to
  `xl_crc` (`xlogreader.c`, `ValidXLogRecord()`), so it covers the
  length and `xl_prev`. Records follow each other across pages of
  `XLOG_BLCKSZ` bytes in segment files of a fixed size ("typically
  16MB", `config.sgml`, `wal_buffers`). Each page begins with a header
  (`xlog_internal.h`, `XLogPageHeaderData`): a magic number that is the
  WAL's version, flag bits, the timeline, `xlp_pageaddr` (the page's own
  position in the WAL) and `xlp_rem_len` (the bytes of a record that
  continues from the page before). The first page of a segment has a
  long header with `xlp_sysid`, the database system's identifier from
  `pg_control`, and the segment and page sizes. The page header has no
  checksum; its fields are checked one by one
  (`XLogReaderValidatePageHeader()`).
* **(b) Binding.** Four mechanisms:
  * **The page's position.** `xlp_pageaddr` must be the position read:
    "This check typically fails when an old WAL segment is recycled,
    and hasn't yet been overwritten with new data yet"
    (`XLogReaderValidatePageHeader()`).
  * **The record before.** In a sequential read `xl_prev` must equal
    the position of the record read before: "This check guards against
    torn WAL pages where a stale but valid-looking WAL record starts on
    a sector boundary" (`ValidXLogRecordHeader()`); in a read from a
    given position, only that it is lower.
  * **The database.** `xlp_sysid` must be `pg_control`'s: "WAL file is
    from different database system".
  * **The timeline.** A page's timeline may not go back
    ("out-of-sequence timeline ID"), and must be in the history
    (`xlogrecovery.c`, `ReadRecord()`).
  A record that continues on the next page must find the flag
  `XLP_FIRST_IS_CONTRECORD` there, and `xlp_rem_len` must agree with
  its length (`XLogDecodeNextRecord()`).
* **(c) The first record that fails.** In crash recovery the redo loop
  reads each next record at the level `LOG` (`xlogrecovery.c`,
  `PerformWalRecovery()`, `ReadRecord(..., LOG, ...)`): a record or a
  page that fails any check is reported at that level
  (`emode_for_corrupt_record()`) and ends the redo ("redo done at"),
  and the server goes on to start. WAL writing then resumes at the end
  of the last valid record: "Copy the valid part of the last block, and
  zero the rest" (`xlog.c`, `StartupXLOG()`); the page is written again
  with the new records, so the bytes after the end are overwritten.
  Where the WAL ended inside a record that continues on a later page,
  the first record written is an `XLOG_OVERWRITE_CONTRECORD` at the
  place of the missing continuation, its page flagged
  `XLP_FIRST_IS_OVERWRITE_CONTRECORD`: "it's wrong to resume writing new
  WAL back at the start of the record that was broken, because
  downstream consumers of that WAL (physical replicas) are not prepared
  to 'rewind'" (`CreateOverwriteContrecordRecord()`). A torn tail and
  damage are not told apart: any record that fails ends the WAL.
* **(d) Preallocation, recycling, zeros.**
  * A new segment is filled with zeros (`wal_init_zero`, on by
    default; off, only its last byte is written), forced, and renamed
    into place (`XLogFileInitInternal()`, `InstallXLogFileSegment()`).
    The reason given is space: "this ensures that space is allocated
    before we need to write WAL records" (`config.sgml`), and "we know
    that we have all the space and ... that all the indirect blocks are
    down on disk" (`XLogFileInitInternal()`), not stale bytes.
  * Old segments are recycled, "renamed to become future segments in
    the numbered sequence" (`wal.sgml`; `wal_recycle`, on by default;
    `RemoveXlogFile()`), with their old contents; their pages fail the
    `xlp_pageaddr` check until written again.
  * A page buffer is set to zeros before use, "so that bytes beyond
    what we've written will look like zeroes and not valid XLOG
    records" (`AdvanceXLInsertBuffer()`). Zeros where a record should
    begin give a length below 24, "invalid record length", and a page
    of zeros fails its magic number: either ends the WAL.
* **(e) Forces.** With `synchronous_commit` on, the default, a commit
  waits for the "local flush of WAL to disk" (`config.sgml`;
  `XLogFlush()`). A new segment is forced before it is renamed, and
  the rename is `durable_rename()`, which forces the file before the
  rename and "the target file and directory after" (`fd.c`). With
  `data_sync_retry` off, the default, a failed flush of data files is a
  PANIC (`config.sgml`).
* **(f) Faults documented.**
  * Data pages written partly at a power loss: guarded by full page
    images in the WAL, `full_page_writes` (`wal.sgml`).
  * "Each individual record in a WAL file is protected by a CRC-32C
    (32-bit) check" (`wal.sgml`).
  * `pg_control` is "theoretically a weak spot": a scan of the WAL
    backwards to find the last checkpoint "has not been implemented
    yet" (`wal.sgml`).
  * A failed force: "the status of data in the kernel's page cache is
    unknown after a write-back failure. In some cases it might have
    been entirely forgotten, making it unsafe to retry; the second
    attempt may be reported as successful, when in fact the data has
    been lost" (`config.sgml`, `data_sync_retry`).
  * Pillai et al. found that PostgreSQL needs small writes, below 200
    bytes, to be atomic (035-04, section 3.5).

### 2.5. Kafka

* **(a) Framing.** A log segment holds record batches (magic 2 and
  later; `DefaultRecordBatch`'s class comment): the base offset (8
  bytes), the length (4), the partition leader's epoch (4), the magic
  byte, a CRC (4), then the attributes, the last offset's delta, two
  timestamps, the producer's ID and epoch, the base sequence, the count
  and the records. "The CRC covers the data from the attributes to the
  end of the batch ... The CRC-32C (Castagnoli) polynomial is used":
  the base offset, the length, the epoch and the magic byte are not
  covered.
* **(b) Binding.** The base offset, the position of the batch's first
  record in the partition's log, counted in records. Recovery checks
  that a batch's last offset lies from the segment's base offset to
  2^31 − 1 above it (`LogSegment.ensureOffsetInRange()`;
  `AbstractIndex.toRelative()`), else a
  `LogSegmentOffsetOverflowException`, which `LogLoader` meets by
  splitting the segment and trying again (`retryOnOffsetOverflow()`, a
  path for old segments; what it does with a stale batch was not
  studied). It rebuilds the offset index and adds an entry about every
  `index.interval.bytes` (4096 by default, `ServerLogConfigs`); an entry
  not larger than the last is refused (`OffsetIndex.append()`,
  `InvalidOffsetException`), and the segment is then emptied
  (`LogLoader.recoverLog()`, "Found invalid offset during recovery.
  Deleting the corrupt segment"). No other check that batches follow
  each other was found in `LogSegment.recover()`. No value per segment
  or per use: segments are new files, not recycled.
* **(c) The first batch that fails.** Without the clean-shutdown
  marker (`.kafka_cleanshutdown`, `CleanShutdownFileHandler`), every
  segment from the recovery point on is recovered
  (`LogLoader.recoverLog()`): `LogSegment.recover()` reads the batches
  until the first whose size is below the least record overhead
  (`FileLogInputStream.nextBatch()`), whose CRC or least size fails
  (`DefaultRecordBatch.ensureValid()`), or whose length passes the end,
  and truncates the segment there, to "lop off any invalid bytes from
  the end of the log and index". `recoverLog()` then deletes every
  later segment not yet flushed ("we had an invalid message, delete all
  remaining log"), with a warning in the log. Segments before the
  recovery point are not read at a start. The documentation names both
  cases and treats them alike: "two kinds of corruption must be handled:
  truncation in which an unwritten block is lost due to a crash, and
  corruption in which a nonsense block is ADDED to the file ... The CRC
  detects this corner case" (`docs/implementation/log.md`). A torn tail
  and damage are not told apart.
* **(d) Preallocation, recycling, zeros.** `preallocate`, default false
  (`LogConfig`): a new segment's file is set to its initial size with
  `RandomAccessFile.setLength()` (`FileRecords.openChannel()`). After a
  crash such a file holds zeros after its last batch: a size of 0 is
  below the least overhead, a `CorruptRecordException`, and recovery
  truncates there. Segments are not recycled.
* **(e) Forces.** None per write by default: `flush.messages` and
  `flush.ms` default to `Long.MAX_VALUE` (`ServerLogConfigs`), "we
  recommend you not set this and use replication for durability"
  (`TopicConfig`). `LocalLog.flush()` forces the segments up to an
  offset (`FileRecords.flush()`, `force(true)`) and the directory when
  a new segment is among them ("for crash consistency"). Durability
  comes from replication: a replica that crashed "must fully re-sync
  again even if it lost unflushed data in its crash" before it rejoins
  (`docs/design/design.md`).
* **(f) Faults documented.** "the OS makes no guarantee of the write
  order between the file inode and the actual block data so in addition
  to losing written data the file can gain nonsense data"
  (`docs/implementation/log.md`); "disk errors are the most common
  problem we observe in real operation of persistent data systems and
  they often do not leave data intact" (`docs/design/design.md`). The
  implementation document still speaks of "the CRC32 of the message
  payload"; batches of magic 2 use CRC-32C over the bytes named in (a).

### 2.6. LMDB: no log, two meta pages

A contrast. LMDB writes a copy-on-write B+tree in one file and keeps no
log; what a crash leaves is decided by two meta pages at the file's
start, not by reading a log's end.

* **(a) Framing.** Each meta page holds a magic number, a version, the
  transaction ID and the trees' roots (`mdb.c`). An open reads both and
  takes the one with the larger transaction ID
  (`mdb_env_read_header()`; `mdb_env_pick_meta()`). No checksum is read:
  the checks are the page's meta flag, the magic and the version.
* **(b) Binding.** The transaction ID; a commit writes the meta page
  of the ID's parity (`mdb_env_write_meta()`, `toggle = txnid & 1`),
  so the other one, the last commit's, is not written.
* **(c) A meta page that fails** its flag or magic refuses the open
  (`MDB_INVALID`); another version gives `MDB_VERSION_MISMATCH`.
* **(d)** No log file; the tree's pages are reused through a free list.
* **(e) Forces.** A commit writes the dirty pages, syncs, and only then
  writes the meta page (`mdb_txn_commit()`: `mdb_page_flush()`,
  `mdb_env_sync()`, `mdb_env_write_meta()`), through the file
  descriptor that syncs unless `MDB_NOSYNC` or `MDB_NOMETASYNC`.
* **(f) Faults documented.** `MDB_NOSYNC`: "a system crash can corrupt
  the database or lose the last transactions"; `MDB_NOMETASYNC`: "a
  system crash may undo the last committed transaction" (`lmdb.h`).
  Pillai et al. found that LMDB needs small writes to be atomic (035-04,
  section 3.5): the meta page has no checksum that would find a torn
  one.

### 2.7. etcd

* **(a) Framing.** A record is a length field of 8 bytes and a
  protobuf record of a type, a CRC and the data, padded to 8 bytes; the
  length's low 56 bits are the record's length and its top byte holds
  the padding: "Each record is 8-byte aligned so that the length field
  is never torn" (`doc.go`; `encoder.go`, `encodeFrameSize()`). The CRC
  is CRC-32C (`wal.go`, `crcTable`) of the data, running: "The CRC
  contains the CRC32 value of all record protobufs preceding the
  current record" (`doc.go`); the encoder adds each record's data to
  one running sum (`encoder.go`).
* **(b) Binding.** The running CRC chains every record to all before
  it, across files: a new file begins with a CRC record that holds the
  previous file's running value (`wal.go`, `cut()`, `saveCrc()`), which
  the reader compares with its own (`ReadAll()`, `CrcType`,
  `ErrCRCMismatch`). Files are named `$seq-$index.wal`, and the
  sequence numbers must follow each other (`isValidSeq()`). No value
  per file: a file's chain begins where the previous file's ended.
* **(c) The first record that fails.** `decodeRecord()` (`decoder.go`):
  a length of 0, or the end of the file, ends the file ("hit end of
  file or preallocated space"). A length that passes the file's end is
  `io.ErrUnexpectedEOF`. A record whose CRC fails or that does
  not parse is a torn write if it lies in the last file and one of its
  512-byte sector pieces is all zeros (`isTornEntry()`), and
  `io.ErrUnexpectedEOF` is returned; otherwise the CRC error. Opened
  for writing, the WAL refuses both; the server then calls `Repair()`
  once, and only for `io.ErrUnexpectedEOF` (`bootstrap.go`,
  `openWALFromSnapshot()`: "we can only repair ErrUnexpectedEOF and we
  never repair twice"). `Repair()` copies the last file to
  `<name>.broken`, truncates it after the last valid record and forces
  it (`repair.go`). Any other error is fatal: "failed to read WAL,
  cannot be repaired". So etcd tells a torn tail from damage, by a
  sector of zeros in the record that fails, and refuses damage.
* **(d) Preallocation, recycling, zeros.** Each new file is
  preallocated to 64 MB (`SegmentSizeBytes`; `file_pipeline.go`,
  `Preallocate()`), and zeros after the last record are its end. After
  a read for writing, the last file is set to zeros from the last valid
  record to its end (`ReadAll()`, `ZeroToEnd()`): "this zero record may
  be followed by non-zero records from a torn write. Overwriting some of
  these non-zero records, but not all, will cause CRC errors on WAL
  open". Files are not recycled.
* **(e) Forces.** `sync()` calls `fdatasync` on the last file when a
  save must be durable (`Save()`, `raft.MustSync`). A new file is made
  as a preallocated temporary file, written with its first records,
  forced, renamed into place, and the directory forced (`cut()`).
* **(f) Faults documented.** In the code's comments above: the torn
  write behind a zero record; the repair limited to one, and to a torn
  tail. The test for a torn write assumes sectors of 512 bytes
  (`minSectorSize`).


## 3. BergDB today

From the code on `main` at `203ba91d` (2026-11-30), read, not run;
line numbers are of that tree. The stream is one sequence of bytes
from position 0 on, stored by `FileStream` in files named by their
first position divided by 100,000 (027-03, section 4).

* **(a) Framing.** Two structures (027-03, sections 6 to 9):
  * **A record** at a multiple of 8: its size (`i32`, a multiple of 8,
    48 or more), the format byte 9, a check of 24 bits, the time, the
    startup position and the top node's position (32 bytes in all);
    then nodes, an end marker, the got-dirty list, padding, and a last
    byte, 10 for a committed record and 0 for one that recovery aborted
    (`RecoverableStream.LAST_BYTE`). The check is the low 24 bits of
    CRC-32C over the database's ID, the record's own position and the
    header's other bytes (`StoredTrans.headerCheck()`, line 110; 028-67,
    C3). Each node has a CRC-32C of its own bytes (`NodeChecksum`;
    027-03, section 9). The got-dirty list, the end marker and the
    padding are under no checksum (027-03, G13); the last byte is a mark
    of the commit, not a check (035-03, section 2.5).
  * **A meta block** of 128 bytes at every multiple of 200,000: the
    magic bytes "berg", the version 156, the time, the position of the
    last record before it (`lastTrans`), the database's ID, the node
    size, its own position, and the last byte 10 (`MetaBlock`). It has
    no checksum (027-03, section 6, "Gaps"; 031-07, M1).
* **(b) Binding.**
  * **The database.** The ID, 16 random bytes made at the creation
    (`DatabaseId.createRandom()`, `SecureRandom`), is in every meta
    block and in every record's check. A block is the stream's only if
    it holds the ID of the stream's first valid block
    (`MetaBlock.isOwn()`, line 262; `readFirstMetaBlock()`, line 1592).
  * **The position.** A meta block holds its own position, and a
    record's check covers its own (028-67, C3). So a block or a record
    of another place or another database is not taken, but once in 2^24
    for a record's header (`StoredTrans.headerCheck()`'s Javadoc).
  * **No value per file, per start or per restore**: the ID and the
    positions are the same in a copy of the database's files, and in the
    deleted files of a restore in place (028-78).
  * **No link to the record before**: no field names the previous
    record or holds its checksum. The meta block names the last record
    before it; a record's startup position names an earlier record, and
    the start checks only that it lies before (027-03, section 8.1).
  * **Order.** The start's records must have positions and times that
    increase strictly (`DbStarter.validateTransactions()`, line 649:
    "non-increasing tpos", "non-increasing tt").
* **(c) The first record that fails.** A start reads before it writes
  (`RecoverableStream.recover()`, line 207):
  * `FileStream`'s open leaves a run of zeros of at most 8 MB at the
    end of the last file out of the stream (`zeroTailLength()`, line
    1997; `ZERO_TAIL_MAX`, line 311; 028-60, part 2);
  * the last valid meta block is found by a search backwards from the
    end (`readLastValidMetaBlock()`, line 1531), and the records are
    walked from the one that it names to the end (`walkTail()`, line
    524): each size, each last byte, each committed record's header
    check, the stream's last committed record parsed whole, and the
    meta block positions after the last valid block where the walk does
    not read a record's content (`foreignBlock()`, line 706);
  * a record that the end cuts is taken as a torn tail if its header
    holds its check, or if its bytes begin a header and only zeros
    follow them to the end (`tornRecordIsOwn()`, line 790); recovery
    then completes it with zeros as an aborted record, by appending,
    held in memory until the start's last check (028-70; 027-03,
    section 7);
  * any other bytes are refused with a `BadTailException` that names
    the cause, P, the end of the last record that is one, and the way
    out: keep a copy of the files and cut the stream at P (028-67, C1);
    nothing has been written.
  So a start takes as a torn tail only a record that the end cuts,
  whose header holds its check or begins a header followed by zeros,
  and zeros at the end of the last file; everything else it refuses,
  whether a crash left it or a storage damaged forced bytes. It cannot
  tell forced bytes that the storage lost at the end from a tail that
  was never forced: both are dropped without an error (035-03, section
  2.3). A stale record of the same database that begins where the
  stream's last record ends, with a later time, passes every check and
  is taken (028-78, `StaleCopyProbe`).
* **(d) Preallocation, recycling, zeros.** No preallocation: a file
  grows by appends up to its capacity (`DbFile.append()`, line 2375),
  and a new file is refused if it exists with bytes in it (`newFile()`,
  line 1762). Files are never recycled or renamed, and are deleted only
  whole, by reclaim's cut (`runCuts()`, line 894). Zeros: the run at
  the end of the last file left out at the open is cut from the file at
  the first append, by a truncation and a force (`cutZeroTail()`, line
  2359): the one place where a byte of a file is written twice
  (`FileStream`'s Javadoc, "A backup by a copy of the files"). A meta
  block of zeros is not valid and is passed over. Writing zeros into a
  new file before use was not taken (028-67, C4).
* **(e) Forces.** With hard sync, the default and the Pub API's only
  setting, every append is forced before it returns
  (`FileChannel.force(true)`: `F_FULLFSYNC` on macOS, `fsync` on Linux;
  `FileStreamIo.forceFile()`; 011-07). A commit returns before that:
  the write buffer is written as one append when 2.5 MB are buffered,
  when a `sync()` waits, or after 50 ms (`Database`'s Javadoc), and
  `sync()` waits for the durable length. A new file is forced and its
  directory forced before it takes appends (`openForRw()`, `OPEN`); the
  last file is forced before a new one is made (`SWITCH`) and before the
  files of a cut are deleted (`CUT`), and the directory is forced after
  each batch of deletes (`runCuts()`). A force that fails fails the
  stream (035-04, section 4.2). With per-append forcing off (Core API
  only) the bytes not forced reach back to the last `SWITCH`, `CUT` or
  `CLOSE` force (035-04, section 3.9).
* **(f) Faults documented.**
  * The contract asks for a prefix: "after a crash ... the stream is a
    prefix of the bytes appended" (`AppendOnlyStream`, "CRASHES"; 014-01,
    section 7); R6 of 010-04 names a partial append, or zeros in its
    place, as the one expected fault, provisional until 028-77.
  * With forcing off, "the OS may write the unforced tail out of order,
    and a power loss or a crash of the OS can then leave a hole in it
    ... Recovery does not handle such a hole" (`FileStream`'s Javadoc).
  * Another database's nodes behind a record's own header pass the
    checks, as a node's checksum covers its bytes, not its place
    (028-67, "Found, not covered by C3"), and another database's stream
    file in the middle, of the same name and length, is accepted (031-08,
    UB-4; 028-77).
  * A deleted copy of the database's own later bytes passes C3 (028-78).
  * The bound of 8 MB "limits a silent repair in the case outside the
    contract, a power loss that destroyed forced bytes and left zeros in
    their place" (`FileStream`'s Javadoc, "A tail of zeros").
  * A meta block has no checksum, and a record's header check is 24
    bits wide (027-03, sections 6 and 8.1).


## 4. The mechanisms compared

Each mechanism found, the systems that use it, and whether BergDB has
it or something equivalent today.

1. **A checksum over each record.** All six logs: SQLite's WAL (two
   32-bit Fibonacci sums), its journal (a sample of every 200th byte),
   LevelDB, RocksDB, PostgreSQL, Kafka and etcd (CRC-32C). The length
   field is outside it in LevelDB, RocksDB and etcd, inside it in
   PostgreSQL; Kafka's base offset and length are outside it. BergDB:
   in part: the header's 24-bit check and each node's CRC-32C; the
   got-dirty list, the end marker and the padding have none.
2. **A record's position in the record.** PostgreSQL, a page's
   position on every page (`xlp_pageaddr`); Kafka, the base offset, a
   count of records and not under the CRC. SQLite and etcd hold no
   position, but their chains fix one. LevelDB and RocksDB: none.
   BergDB: yes, in each record's check and in each meta block (C3).
3. **A value of the log's identity.** Per database: PostgreSQL's system
   identifier in each segment's first page, with the timeline. Per
   file: RocksDB's log number in each recyclable record. Per use of a
   file: SQLite's salts, new at each reset of the WAL. Per transaction:
   SQLite's journal nonce. LevelDB, Kafka and etcd: none. BergDB: per
   database only, the ID; no value per file, start or restore (028-78).
4. **A chain to the record before.** SQLite's WAL (a cumulative
   checksum from the header on), etcd (a running CRC, carried across
   files by a CRC record) and PostgreSQL (`xl_prev`, the previous
   record's position, under the CRC). LevelDB, RocksDB and Kafka: none.
   BergDB: no; a meta block names the last record before it.
5. **Order or sequence checked at recovery.** RocksDB, sequence
   numbers continuing from one WAL to the next under point-in-time
   recovery; Kafka, offsets increasing in the rebuilt index, sparsely;
   etcd, the files' sequence numbers; PostgreSQL, the timeline. BergDB:
   yes, positions and times strictly increasing in the start's records
   (`DbStarter.validateTransactions()`).
6. **A commit mark.** SQLite's WAL, the commit frame (frames after the
   last one are not taken); its journal, the page count written after a
   sync. LevelDB, RocksDB, Kafka and etcd frame atomic batches, with no
   separate mark. PostgreSQL's commit records were not read here.
   LMDB's meta page is the commit itself, written after a sync. BergDB:
   the last byte 10, a mark and not a check.
7. **Recycled log files.** SQLite (the WAL used again), PostgreSQL
   (`wal_recycle`, on by default), RocksDB (`recycle_log_file_num`, off
   by default). Each that recycles binds records to the use of the
   file: salts, page positions, log numbers. LevelDB, Kafka and etcd
   make new files. BergDB: no recycling; a new file can get a deleted
   file's blocks (035-02).
8. **Zero-filling or preallocation.** PostgreSQL fills each new segment
   with zeros and forces it before use (`wal_init_zero`, on by
   default), for space; etcd preallocates 64 MB and sets the tail after
   the last valid record to zeros at an open for writing; Kafka can
   preallocate (off by default); SQLite pads a commit to a sector.
   LevelDB and RocksDB read zero headers as preallocation. BergDB: no;
   writing zeros before use was considered and not taken (028-67, C4;
   028-78, (c)).
9. **Telling a torn tail from damage.** etcd only: a sector of zeros
   in the record that fails, in the last file, makes it torn; anything
   else is damage and refused. RocksDB chooses a policy by mode and says
   that it cannot tell; LevelDB tells them by place (a short record at
   the end of the file); SQLite, PostgreSQL and Kafka take the first
   failure as the end. BergDB: by its form: a record that the end cuts,
   with a header that holds its check or begins one followed by zeros,
   or zeros at the end, is torn; everything else is refused.
10. **What a start does at the first failure.** Takes it as the end:
    SQLite, PostgreSQL, RocksDB under point-in-time recovery. Truncates
    the file there: Kafka (and deletes the later segments), etcd (after
    a copy, for a torn tail). Goes on past it: LevelDB by default,
    RocksDB's skip mode. Refuses: RocksDB's absolute mode, etcd for
    damage, LMDB for a bad meta page. BergDB: refuses before writing,
    with P and the way out, but for the torn tail of item 9.
11. **Writing over the tail after recovery.** SQLite (new frames over
    the frames after the last commit), PostgreSQL (the last page written
    again; an overwrite record where a continuation is missing, as
    replicas cannot rewind), Kafka (truncation), etcd (zeros to the end;
    truncation in a repair). LevelDB starts a new log file. BergDB:
    appends the completion of a torn record; truncates only a zero tail
    (028-60), the question of 028-77.
12. **An end recorded outside the log's bytes.** Kafka's recovery
    point and clean-shutdown marker; PostgreSQL's checkpoint position in
    `pg_control`; RocksDB's sizes of synced WALs in the MANIFEST
    (optional); LMDB's meta pages. BergDB: none; the forced position is
    not in the files (035-03, section 2.3).

The same in brief, for the logs (Y yes, N no, P in part, o an option
that is off by default, - not read); item 3 in two rows, a value per
database and a value per file or per use of a file; items 10 and 11 in
the text only:

| Mechanism           | SQLite WAL | LevelDB | RocksDB | PostgreSQL | Kafka | etcd | BergDB |
|---|---|---|---|---|---|---|---|
| 1. Record checksum    | Y | Y | Y | Y | Y | Y | P |
| 2. Position in it     | N | N | N | Y | P | N | Y |
| 3. Per database       | N | N | N | Y | N | N | Y |
| 3. Per file or use    | Y | N | o | N | N | N | N |
| 4. Chain              | Y | N | N | Y | N | Y | N |
| 5. Order checked      | N | N | Y | P | P | Y | Y |
| 6. Commit mark        | Y | N | N | - | N | N | P |
| 7. Recycled files     | Y | N | o | Y | N | N | N |
| 8. Zeros or prealloc. | P | N | N | Y | o | Y | N |
| 9. Torn told apart    | N | P | N | N | N | Y | P |
| 12. End outside log   | N | N | o | Y | Y | N | N |


## 5. Open questions for 035-03

Each is a question that the sources do not settle for BergDB; none is a
recommendation.

1. **A value that a stale copy does not share.** The systems that
   recycle files bind a record to one use of its file: SQLite's salts,
   RocksDB's log number, PostgreSQL's page positions. 028-78's (b) is of
   that kind, and its notes say that a value made at each start would
   not be in the stream before it, which 031-06's deterministic stream
   excludes. SQLite's salts are drawn at random at each reset, and
   RocksDB's value is the log file's number: does either shape fit a
   deterministic stream, and where would the value be kept?
2. **A chain at a restore's seam.** 028-78 found that a chain of the
   record before does not separate a restored stream from its deleted
   copy right after the backup's end. PostgreSQL's `xl_prev` and
   SQLite's cumulative checksum are such chains, each in a system that
   also has a value per use (question 1). Does a chain add anything to
   BergDB's C3 once the position and the ID are in the check, for the
   faults of 035-02?
3. **A torn tail told from damage.** etcd takes a record as torn when
   a 512-byte piece of it is all zeros; BergDB takes a cut record
   followed by zeros. If 035-03's contract makes the bytes after the
   last force arbitrary (its section 2.1), zeros are one case of them:
   does the contract keep a rule for zeros apart, as etcd and BergDB do,
   or treat all bytes alike, as SQLite, PostgreSQL and Kafka do?
4. **The tail written over.** Four of the six logs write over or cut
   their tail after a crash; PostgreSQL writes an overwrite record in
   place of a missing continuation because its replicas "are not
   prepared to 'rewind'". 028-77 weighs replication by files against a
   rewrite of the tail: does a replica of BergDB's files have the same
   need, and does (B), or (D) of 035-03, section 2.6, meet it?
5. **Damage at the end, without a word.** SQLite, PostgreSQL and Kafka
   end the log at the first failure with a notice or a warning;
   RocksDB's point-in-time mode adds checks that nothing durable lies
   beyond the point (later WALs' sequence numbers, files with newer
   data). 035-03, section 2.3, bounds what a start may drop to one
   largest append and asks that a start report what it dropped: is there
   a check in BergDB's stream that plays the part of RocksDB's (a record
   or a block known durable after the point of failure)?
6. **Bytes outside every check.** Kafka's base offset and length,
   LevelDB's, RocksDB's and etcd's length fields are outside their
   CRCs; in BergDB the got-dirty list, the end marker, the padding and
   the meta block are under no checksum, and the nodes are not tied to
   their place (028-67). Which of these does the walk of the tail read,
   and which can let a stale record through (031-07's N4 and N5)?
7. **The width of the check.** Every CRC seen is 32 bits; RocksDB's
   comment weighs its 32-bit log number against "a false positive on
   the 32-bit CRC". BergDB's header check is 24 bits, and 028-67 counts
   1 in 16.7 million for bytes of another place. Is that width enough
   when a stale record must also begin at a record's end (028-67, "Why
   three bytes suffice"), now that 028-78 shows stale records that pass
   it by design rather than by chance?
8. **Zeros written before use.** PostgreSQL fills every new segment
   with zeros and forces it before use, for space, not for stale bytes,
   and accepts the cost: the practice nearest to 028-67's C4 and
   028-78's (c), which were not taken for their cost (each stream file
   written twice, up to 20 MB written before a file takes a record).
   Was that cost measured on F53 and s1, beside the cost of a force
   that BergDB pays today?
9. **A durable end outside the bytes.** Kafka records a recovery point
   and a clean shutdown; PostgreSQL a checkpoint position; LMDB its meta
   pages. 035-03 asks whether the stream marks a clean stop (sections
   2.2 and 2.7): would such a mark change what a start may take as torn
   after a crash that follows a clean stop?
10. **Points not verified here.** RocksDB's preallocation of WAL files
    and whether a new WAL's directory is synced; the default of
    `synchronous` in SQLite's WAL mode; how PostgreSQL's recovery
    treats commit records at the end; Kafka's checks of a segment's
    name. Each needs a reading of more of its source.


## Log

2026-11-30. Created at Frans's direction, one of the readings for
035-03 after 035-04: SQLite, LevelDB, RocksDB, PostgreSQL, Kafka, LMDB
and etcd read in their documentation and source at the tags named
(section 1.2), and BergDB's code on `main` at `203ba91d`; nothing run.
Sections 1 to 5: the method, each system with the questions (a) to
(f), BergDB with the same, twelve mechanisms compared, and ten open
questions.
