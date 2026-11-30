# 035-06. A reading of Rebello et al., ATC 2020: what a failed fsync leaves

Created 2026-11-30 by Frans Lundberg. Status: open.

A reading of one paper for 035-03, at Frans's direction (2026-11-30):
what the paper finds of what file systems do when an fsync fails and
of how applications cope, and for each finding what it means for
BergDB's code as it is on `main` at `203ba91d`, with the evidence. It
is the second reading, after 035-04, whose paper left a failed force
out (035-04, section 2 and question 9). This is not a decision: it
recommends no option of 028-77 or 028-78 and proposes no storage
model. Where the paper does not settle a question for BergDB, the
question is listed in section 5. What is said of BergDB's code was
read in the code, with the file and the method named; what is said of
file systems and applications is the paper's, cited by section;
nothing was run for this reading.

The paper: Anthony Rebello, Yuvraj Patel, Ramnatthan Alagappan, Andrea
C. Arpaci-Dusseau, Remzi H. Arpaci-Dusseau, "Can Applications Recover
from fsync Failures?", 2020 USENIX Annual Technical Conference (USENIX
ATC '20), 2020, pages 753 to 767;
<https://www.usenix.org/system/files/atc20-rebello.pdf>. Read in full
on 2026-11-30, the version in the conference's proceedings, not the
longer one in ACM Transactions on Storage (2021); its PDF is not kept
in the repository. Its sections, tables and questions are cited as
"paper, 3.3.1", "paper, Table 1, Q4"; the observations of its
discussion as "paper, 5, #7".

Short names used below, as in 035-04: ext4-o for ext4 with
data=ordered, the default, and ext4-dj for ext4 with data=journal, the
paper's "ext4 data mode"; xfs and btrfs. The paper's kinds of error:
OV (an old value returned after a new one, or after a success), FF (a
false failure: an operation reported failed whose new value is
returned later), KC and VC (corrupt keys and values returned), KNF (a
key reported inserted and not found later). A force is BergDB's
`FileChannel.force(true)`; a failed force, an `IOException` from it.


## 1. The paper in brief

### 1.1. What it asks

* **The case that started it** (paper, 2). PostgreSQL retried an fsync
  that had failed. On Linux file systems the pages whose write failed
  are marked clean when fsync fails, so the second fsync found nothing
  to write and succeeded, and PostgreSQL went on to truncate its
  write-ahead log: data lost. PostgreSQL changed to crash and restart
  on a failed fsync, without retrying it, and WiredTiger (MongoDB) and
  MySQL followed. POSIX says only that outstanding I/O is not
  guaranteed to have completed when fsync fails.
* **Two questions** (paper, 1): what a file system does after it
  reports a failed fsync, and how data-intensive applications react to
  one.

### 1.2. How it measures

* **File systems** (paper, 3.2, 3.2.2): ext4-o, ext4-dj, xfs and btrfs,
  default `mkfs` and mount options, Ubuntu with Linux 5.2.11.
* **Faults** (paper, 3.2, 6): EIO only. A device-mapper target of the
  authors' (dm-loki) fails one write request to one sector or block,
  once, and lets every other request succeed: a single transient write
  fault. ENOSPC, EDQUOT, EBADF and EINVAL are left out, as they can be
  found before anything is written.
* **Two workloads** (paper, 3.2.1). w_su: overwrite the middle page of
  a file of three pages, then fsync, fsync, sleep 40 s, close. w_ma:
  open for appending, write 4 KiB, fsync, sleep 40 s, write 4 KiB,
  fsync, sleep 40 s, close; "representative of" an application that
  appends to a log and forces it. Each is run with the fault at the
  i-th write of each block, one at a time; debugfs, xfs_db and
  SystemTap show the blocks and the pages' state.
* **Eleven questions** (paper, 3.2.3), Q1 to Q11, answered for each
  file system in Table 1: which block's fault fails fsync, whether the
  metadata is persisted, what is retried, whether the page is dirty or
  clean and matches the disk, which fsync reports the fault, what
  becomes unavailable, where holes or blocks not overwritten occur,
  and whether fsck finds them.
* **Applications** (paper, 4.1, 4.2). CuttleFS, a FUSE file system with
  a page cache of its own, emulates the file systems' three reactions:
  ext4-o and xfs (page clean, its new content kept, the error at once),
  ext4-dj (clean, new content, the error at the next fsync), btrfs
  (clean, content reverted to the disk's, at once). One fault in a data
  block; the workload inserts or updates one key-value pair (keys of 2
  B or 1 KB, values of 2 B or 12 KB). Table 2 gives, for each error,
  the environments where it shows, of four: the application going on
  or restarted (App=KeepGoing, App=Restart), and the cache kept or its
  clean pages evicted (BufferCache=Keep, BufferCache=Evict; an
  eviction, a cleared cache or a restarted file system). A restart of
  the machine is App=Restart with BufferCache=Evict.
* **Five applications** (paper, 4, 4.3), each in its most durable
  configuration: Redis 5.0.7 (append-only file, fsync per operation),
  LMDB 0.9.24, LevelDB 1.22 (log forced after every write), SQLite
  3.30.1 (rollback journal and WAL) and PostgreSQL 12.0 (default and
  direct I/O).

### 1.3. What it found: file systems (Table 1)

* **Q1, what fails fsync** (paper, 3.3.4): a fault of a data block or a
  journal block, in all four configurations. A fault of a metadata
  block when the journal is checkpointed does not, as metadata goes to
  the journal at the fsync.
* **Q2, metadata after a data fault**: persisted on ext4 (the inode's
  times, size and pointer to the new block, and the block bitmap) and
  on xfs (the size only after a later fsync that succeeds); not on
  btrfs (paper, 3.3.1 to 3.3.4).
* **Q3, retries**: no file system retries a data or journal block; xfs
  retries metadata writes, by default without limit, and shuts down
  when a limit is reached.
* **Q4, the page after a failed fsync**: marked clean on all four. Not
  the VFS's doing: each file system's own handler that writes pages
  (`ext4_writepages`, `xfs_vm_writepages`, `btrfs_writepages`) clears
  the dirty bit before it submits the write and does not set it again
  on failure, to avoid leaking memory (paper, 3.3.4; for ext4, for a
  USB stick removed while in use, footnote 5).
* **Q5, memory against disk**: on ext4 and xfs the clean page holds the
  new content, which the disk does not; a read sees the new bytes while
  the page is in the cache and the old ones after it has left it
  (paper, 3.3.1, 3.3.2). Btrfs reverts the page, and related metadata,
  to the disk's state (paper, 3.3.3).
* **Q6, which fsync reports**: the one that met the fault, except on
  ext4-dj: there the data go to the journal first, the first fsync
  succeeds, the write to the block's place fails at the checkpoint,
  and the next fsync fails, a "failed intention" (paper, 3.3.1).
* **Q7**: every fault is logged to syslog.
* **Q8, Q9, unavailability**: a fault of a journal block makes the file
  system unavailable on all four (ext4 and btrfs remount read-only, xfs
  shuts down, and every later read and write fails); a fault of a
  metadata block at a checkpoint does so on xfs and btrfs. On ext4 it
  is logged and the file system goes on, inconsistent, and the next
  fsync returns success (paper, 3.3.1).
* **Q10, the file after a data fault**: on ext4, non-overwritten blocks
  (NOB) anywhere, the end of the file included: the inode points to the
  block and the bitmap marks it used, while the block holds "the
  original block contents"; on xfs only within the file, as the size is
  not increased when blocks of the last journal transaction fail; on
  btrfs, a hole, when the application writes again at the file
  descriptor's offset, which the revert did not move back (paper, 3.3.1
  to 3.3.3; Table 1, note D).
* **Q11**: no file system advises running a checker; fsck finds nothing
  on ext4 and xfs; btrfs's checker finds holes.
* **Mount options**: ext4's `data_err=abort` and `errors=remount-ro`
  did not change the results; the authors filed a bug report (paper,
  3.3.1).

### 1.4. What it found: applications (Table 2)

* **Redis** does not check fsync's result and reports success
  regardless; after a restart with the cache evicted it gives OV, KC,
  VC and KNF on ext4-o, xfs and ext4-dj, and after any restart OV and
  KNF on btrfs (paper, 4.3).
* **LMDB**: FF on ext4-o and xfs (a fault in a sector of its metadata
  page that it does not need; the old transaction ID it writes back is
  in memory only); OV and VC on ext4-dj after an eviction (paper, 4.3).
* **LevelDB** fails the write and does not update its memtable when the
  log's fsync fails. On ext4-o and xfs it gives FF only with App=Restart
  and BufferCache=Keep: the restart builds a table from the log entry
  that the page cache still holds; after an eviction its checksums
  reject the entry. On ext4-dj: OV and KNF from the log, KC, VC and KNF
  from tables (paper, 4.3).
* **SQLite**: in rollback mode it restores its memory from the rollback
  journal read through the page cache: FF and VC after an eviction on
  ext4-o and xfs, FF in every environment on btrfs. In WAL mode, FF
  with App=Restart and BufferCache=Keep on ext4-o and xfs, as LevelDB.
  On ext4-dj, FF in rollback mode, VC and KNF in both modes (paper,
  4.3).
* **PostgreSQL**, default: crashes on a failed fsync, so that a
  checkpoint is made again after the restart (paper, 2). On ext4-o and
  xfs it gives FF with App=Restart, with the cache kept, and evicted,
  depending on the block: the restart reads a valid log entry from the
  page cache; "if the file system were to also crash and restart, the
  page cache would match the on-disk state". On
  ext4-dj, OV and KNF after a restart with the cache evicted: the
  checkpoint's fsync succeeded, the log was truncated, and an update
  lost existing keys. With direct I/O for the log: no FF; OV and KNF
  remain on ext4-dj for the table files (paper, 4.3).
* **None retries a failed fsync** (paper, 5, #7).

### 1.5. Its conclusions

* File systems differ after a failed fsync, and POSIX should say what
  is expected (paper, 5, #1); copy-on-write (btrfs) handles it better
  than journaling (paper, 5, #2).
* ext4-dj gives "a false sense of durability": an application cannot
  tell whether an error of fsync concerns the latest operation or an
  earlier one (paper, 5, #3).
* FreeBSD's VFS marks a page dirty again after a failed write, except
  when the device is removed; Linux leaves it to each file system
  (paper, 5, #5). Applications treat all file systems of one operating
  system alike (paper, 5, #6).
* No strategy of the five is sufficient; direct I/O, as PostgreSQL's
  log, "may best handle fsync failures"; an application that knows that
  a file system keeps the new content could dirty the pages again by
  rewriting a byte (paper, 5, #7).
* Recovery that reads the page cache is wrong: "Applications should
  read the on-disk content of files when performing recovery" (paper,
  5, #8). Recovery should be tested with faults below the file system,
  or with CuttleFS (paper, 5, #9).
* After a failed fsync an application can assume only that the file
  system met a fault and that the data "may have either been persisted
  partially, completely, or not at all"; the crash-and-restart fix
  "does not always work" (paper, 7).


## 2. Its limits for BergDB

* **Linux of 2019 only.** Three file systems on Linux 5.2.11. s1 runs
  Linux 7.0.0 with ext4 (035-01, section 5); the paper says nothing of
  later kernels. No APFS or HFS+ (macOS, F53's file system), where
  `FileStream` forces with `F_FULLFSYNC` (011-07); no Windows; no
  Android and its file systems; no ZFS or network file system. Nothing
  below is known of those systems from the paper, and nothing is
  guessed here.
* **Java's layer.** The paper calls fsync directly. BergDB calls
  `FileChannel.force(true)`, which reaches `fsync` on Linux and
  `F_FULLFSYNC` on macOS by 011-07's audit (2026-10-14). How the JDK
  turns an error of the system call into an `IOException`, and what an
  interrupt during the call does with such an error, are not in the
  paper and were not read for this reading.
* **One kind of fault.** A single transient write fault in one block or
  sector. No full disk (excluded, paper, 3.2), no fault of a read, no
  device that loses a write that it reported done, no power loss after
  the fault: a restart of the machine is modelled as App=Restart with
  BufferCache=Evict (paper, 4.2), without the crash states that
  035-04's paper builds.
* **File forces only.** Both workloads force files. No fsync of a
  directory, and no truncate, unlink or rename after a fault, is
  studied; BergDB forces directories and truncates once (section 4).
* **One descriptor.** The second fsync of w_su and w_ma is on the same
  file descriptor as the failed one. A force through a descriptor
  opened after the failure, which BergDB's start makes (section 4.2),
  is not studied.
* **Applications under emulation.** Table 2 is measured on CuttleFS,
  with one key-value pair; "A complex workload may exhibit more errors
  or mask the ones we observe" (paper, 4.3).
* **Other protocols than BergDB's.** The paper's findings on
  overwrites in place (w_su; LMDB's metadata pages, SQLite's rollback
  journal and main file, PostgreSQL's table files and checkpoints)
  concern operations that BergDB does not make on its stream. Its
  findings on a log that is appended to and forced (w_ma; the logs of
  Redis, LevelDB, SQLite in WAL mode and PostgreSQL) are BergDB's case:
  `FileStream` appends, forces, and fails on a failed force (section
  3.1).


## 3. The findings, and what they mean for BergDB

### 3.1. A force after a failed one writes nothing

* **The paper** (paper, 2; 3.3.1; Table 1, Q3, Q4). On ext4, xfs and
  btrfs the pages of a failed fsync are clean after it, and no data or
  journal block is retried; on ext4-o the second fsync of w_su writes
  the inode to the journal and no data block (paper, 3.3.1). In
  PostgreSQL's case the second fsync succeeded "without actually
  writing data to disk" (paper, 2). Retrying is no way out, and none of
  the five applications retries (paper, 5, #7).
* **BergDB, read in the code.** No force follows a failed one in the
  same `FileStream`, except after an interrupt (section 3.7):
  * each force's `IOException` becomes the stream's failure, the field
    `ioException`: in `DbFile.append()` (line 2429),
    `DbFile.forceWritten()` (2338), `DbFile.cutZeroTail()` (2364),
    `openForRw()` (1959) and `runCuts()` (926);
  * `checkIOException()` (line 1740) is the first step of `append()`,
    `read()` and `pretruncate()`, so after a failure the stream
    writes, forces and reads nothing more; `runCuts()` ends at its next
    batch (`ioException != null`, line 901); `close()` makes its
    `CLOSE` force only if the stream has not failed (`failure == null`,
    line 640);
  * above it, `BufferedStream.flushToStream()` publishes no byte of a
    failed append and calls `stopAfterFailure()` (lines 512 to 517,
    619); the listener's `appendFailed()` is
    `StorageManager.handleStreamException()` (line 376), which sets the
    storage's error and closes the stream; rule D1's durable length no
    longer moves (`computeRules()`, line 228), a waiting
    `StorageManager.sync()` throws, and `Db.sync()` fails the database
    (`failOnStorage()`, line 3772: "The database takes no more
    transactions or reads and must be restarted"; 005-30).
* **Tested.** `FileStreamPowerLossTester.testFailedForce()` (line 460):
  a failed file force and a failed directory force are not
  acknowledged, the durable length stays 0, no handle is left open.
  `StorageFaultTester` (harness 6.2 of 018-01) throws an `IOException`
  at each call of `FileStreamIo`, forces included, and checks that the
  database fails, that the lock is released, and that a restart holds
  every transaction that a sync() confirmed.
* **Status.** BergDB does what the paper's applications learned: it
  does not retry, and a failed force fails the database; this is
  035-03's sentence 3 ("the database stops and does not force again"),
  as the code has it. The exception is the interrupt (section 3.7).

### 3.2. What the files hold after a failed append

* **The paper** (paper, 3.3.1 to 3.3.3; Table 1, Q2, Q5, Q10). After a
  data block of an append fails:
  * ext4 (both modes) persists the inode with the new size and the
    pointer to the block, and the bitmap: the file holds a
    non-overwritten block, at its end if the failed append was the
    last, with the block's earlier contents;
  * xfs does not increase the size on the disk when blocks of the last
    journal transaction fail; a later fsync that succeeds does, which
    leaves the non-overwritten block within the file;
  * btrfs reverts the file to its state before the append, on the disk
    and in memory; a hole appears only if the application writes again
    at the descriptor's offset.
* **BergDB, read in the code.** After a failed `APPEND` force nothing
  more is written (section 3.1), and `DbFile.append()` never writes at
  a descriptor's offset: it checks that the file's length is the one it
  holds (`rfile.length()`, line 2400, "Was it modified by someone
  else?") and seeks to it (line 2409) before each write. So btrfs's
  hole does not arise from `FileStream`. What a start finds after a
  restart of the machine, by the paper's rows and the start's code:
  * btrfs: the last file as before the failed append, a prefix, the
    contract's case (014-01, section 7);
  * xfs: the size without the failed append, as xfs persists it only
    with a later fsync that succeeds (paper, 3.3.4) and `FileStream`
    makes none: a prefix;
  * ext4: the last file's length includes the failed append, and its
    failed block holds whatever the device held there. The paper's
    fault is one block; an append of `FileStream` is up to 5 MB, many
    blocks, and the fsync writes all of them, so the failed block can
    be anywhere in the append. At the end of the file: a run of zeros
    of at most 8 MB is left out at the open (028-60, part 2;
    `zeroTailLength()`); other bytes are refused before the start
    writes (028-67, C1 and C3), unless they pass C3, as 028-78's
    deleted copy of the database's own later bytes would. Before
    written bytes of the append: a hole. Recovery does not handle a
    hole of zeros with later bytes intact: "the database may refuse to
    start, or start and fail reads" (`FileStream`'s Javadoc, "A known
    limit", lines 215 to 220, after 005-83's 56 hole images); a hole of
    other bytes was not studied.
* **What the paper adds.** Two ways to tails that so far came only from
  a kill on APFS or from forcing off, on Linux and without a power
  loss: a write fault in an append on ext4 leaves other bytes in the
  last file, at its end (035-02's case) or as a hole within the append
  (005-83's case). The paper says "the original block contents" and
  not whose bytes those are for a block that the append newly
  allocated.
* **Status.** At the end of the file the start handles it as a tail
  after a kill (028-60, 028-67); a hole within the append it does not
  handle. Not tested with a write fault. Open (section 5, question
  5).

### 3.3. A restart reads the page cache, not the disk

* **The paper** (paper, 4.3; Table 2; 5, #8). On ext4-o and xfs, a
  restarted application whose fsync of a log failed reads the log entry
  from the page cache, valid, and takes it: FF for LevelDB, SQLite in
  WAL mode and PostgreSQL. PostgreSQL's crash-and-restart does not
  avoid it; a restart of the file system, or of the machine, would.
  After the pages leave the cache, the blocks read as their contents
  on the disk.
* **BergDB, read in the code.**
  * `Database`'s Javadoc ("Errors", lines 29 to 38): a failed database
    does no more work, "the application should then end its process;
    the next start recovers the database as after a crash: a failed
    transaction is there if it was written before the failure, and
    otherwise not". `failOnStorage()`'s message says that the database
    "must be restarted".
  * After a failed force, `handleStreamException()` closes the stream
    on the thread that met the failure, and `FileStream.close()`
    releases the directory's lock (`unlockDir()`): a start in the same
    JVM, or in a new process, can open the directory at once.
  * A start reads the files through the operating system's cache:
    `zeroTailLength()` with a `RandomAccessFile`, the stream's reads
    with positional reads on `FileChannel.open(path, READ)`
    (`FileStreamIo.openRead()`). No file of the stream is opened for
    direct I/O anywhere in `java/src`. `openForRw()` forces the last
    file (`OPEN`) and its directory before it takes appends (lines
    1932, 1933).
* **What follows, on ext4 and xfs, while the pages stay in the cache**
  (from the paper's Q4 and Q5 and the code above; not run):
  * the start reads the failed append's bytes, BergDB's own records,
    whole, which pass every check, C3 included; recovery takes them,
    and the transactions whose sync() threw are in the database (FF,
    which the Javadoc's "there if it was written" allows);
  * the `OPEN` force finds no dirty page of them to write; whether it
    reports the earlier failure through its new descriptor is not in
    the paper (section 2); if it returns, the start goes on;
  * the database appends after those records and forces, and its
    syncs return. On ext4 the size was on the disk already; on xfs the
    next force that succeeds persists it, and the failed blocks become
    a non-overwritten block within the file (paper, 3.3.2);
  * when the pages leave the cache (memory pressure, a restart of the
    machine), reads of those blocks give the disk's contents: damage in
    the middle of the forced stream, not at its tail. BergDB's checks
    of such damage are a best effort (010-04, R6; `Database`,
    "Errors"): a node's checksum at a load, a start's walk where the
    damage is in the walked tail, or wrong values with no error.
* **The same from BergDB's own start.** A start whose `OPEN` force
  fails, as after a kill that left pages whose write then fails, throws
  from the constructor (`closeAfterFailedOpen()`); a second start finds
  the pages clean, and by the paper its force writes nothing of them.
* **On btrfs** the restart reads the reverted file: the failed
  transaction is absent, as its failed sync said (paper, Table 1,
  Q5).
* **Status.** Not handled; not tested (section 3.10). The Javadoc's
  "as after a crash" holds after a crash of the machine; an ended
  process leaves the operating system's cache, which on ext4 and xfs
  differs from the disk after a failed force.

### 3.4. ext4 with data=journal reports a failure one fsync late

* **The paper** (paper, 3.3.1; Table 1, Q6; Table 2; 5, #3). On ext4-dj
  an fsync succeeds once the data are in the journal; when the write
  to the block's place fails at the checkpoint, the next fsync fails.
  Applications that check fsync and report its failure lose there
  what they had reported done: once the cache is evicted, LevelDB,
  SQLite and PostgreSQL give OV, VC or KNF, and PostgreSQL truncated
  its log after a checkpoint whose fsync had succeeded.
* **BergDB, read in the code.** A force that returns completes the
  append: `DbFile.append()` advances `fileLength` and `forcedLength`
  (lines 2423, 2425), `BufferedStream` publishes the length
  (`dataAppended()`, line 576), D1 follows, and a waiting sync()
  returns. By the paper, on ext4-dj a sync() can return for a
  transaction whose block is not written to its place; the next force
  of that file fails, and the database fails then, after the sync().
  Once the pages leave the cache, the transaction reads as the
  block's earlier contents.
* **What it means.** "Transactions that a sync() has returned for are
  safe" (`Database`, "Errors") does not hold on ext4-dj under such a
  fault, and ext4-dj does not give 035-03's sentence 1 ("every byte
  before a force that has returned stays as written") there. BergDB
  cannot see it at the force that covered the bytes. The next force
  may be of another file: with per-append forcing on, a new file's
  first force is its `OPEN`; whether the late failure is reported by a
  force of another file is not in the paper.
* **Status.** Outside what BergDB can detect; from the paper only.

### 3.5. Faults that no fsync reports

* **The paper** (paper, 3.3.1, 3.3.4; Table 1, Q1, Q8, Q11). A fault of
  a metadata block during a checkpoint fails no fsync. On ext4 it is
  logged, the file system goes on in an inconsistent state, and the
  next fsync succeeds; xfs retries and shuts down, btrfs remounts
  read-only. fsck does not find it on ext4. The paper leaves ext4's
  handling of metadata faults out of its tables (footnote 4).
* **BergDB.** No call of BergDB's can see such a fault: it is damage of
  forced bytes, the storage's to prevent (010-04, R6).
* **Status.** Outside the contract by R6; from the paper only.

### 3.6. A fault of the journal makes the file system unavailable

* **The paper** (Table 1, Q8, Q9). ext4 and btrfs remount read-only,
  xfs shuts down; every later write fails, and on xfs every read.
* **BergDB, read in the code.** The failed force fails the stream
  (section 3.1). A start needs write access: `lockDir()` opens
  `bergdb.lock` with `RandomAccessFile(file, "rw")`, and `openForRw()`
  opens the last stream file through `FileStreamIo.open()`, also
  "rw"; on failure the open throws an `IOException` that names the
  file (`FileStream`'s constructor Javadoc, 028-82). So on a file
  system remounted read-only a start is refused and writes nothing.
* **Status.** No wrong data by the code; not tested on a remounted
  file system.

### 3.7. The forces that are made again: an interrupt

* **The paper.** As section 3.1: a second fsync after a failed one, on
  ext4 and xfs, finds clean pages. The paper does not discuss
  interrupts.
* **BergDB, read in the code.** Three places force again:
  * `DbFile.force()` (lines 2304 to 2324): on a
    `ClosedByInterruptException` it opens the file again
    (`rfile = io.open(file)`, line 2315) and forces through the new
    handle;
  * `FileStream.forceDirectory()` (line 2042): forces again;
  * `Util.writeFileDurably()` (line 651): writes `created.txt.tmp`
    again, forces, renames and forces the directory: a new write that
    dirties the pages again, as the paper's suggestion of rewriting
    does (paper, 5, #7).
* **Interrupts, read in the code.** Each of the three clears the
  thread's interrupt flag before it starts, so an interrupt must come
  from another thread during the force; BergDB does not interrupt its
  writer thread (`BufferedStream.consume()`, line 288: "An interrupt
  from outside, such as ThreadGroup.interrupt()").
* **What it means.** If a force whose thread was interrupted had failed
  in the system call, and the JDK reported it as a
  `ClosedByInterruptException`, `DbFile.force()`'s second force would
  find clean pages on ext4 and xfs, by the paper, and could return. The
  JDK's behaviour there was not read.
* **Status.** Open (035-04, question 9; section 5, question 4).

### 3.8. With per-append forcing off

* **The paper** (paper, 3.3.4). The pages are marked clean by each file
  system's handler that writes pages; the paper tests it only through
  an fsync, not a write-back that the operating system starts on its
  own.
* **BergDB, read in the code.** With forcing off (`FileStream(dir,
  false)`, the Core API only; the Pub API uses `new FileStream(dir)`,
  `DatabaseBuilderImp`, line 390), an append returns after its write,
  D1 means written, and the forces left are `OPEN`, `SWITCH`, `CUT`,
  `CLOSE` and `ZERO_TAIL` (`FileStreamIo.Force`'s Javadoc). The
  promise is that a completed append survives a crash of the process
  (`AppendOnlyStream.append()`'s Javadoc), which rests on the
  operating system's cache.
* **What it means.** If the operating system's own write-back of such
  bytes fails on ext4 or xfs, the bytes stay in the cache, clean, until
  they leave it: a kill and a restart within that time read them, a
  later read gets the disk's contents. When BergDB hears of the
  failure, at its next force of the file or never, is not in the paper.
* **Status.** Forcing off promises less already (005-47); the paper
  adds a way to lose bytes that a crash of the process alone would have
  kept. Not tested.

### 3.9. Beside 035-03's candidate

* **Sentence 1**, every byte before a force that has returned stays as
  written. The paper shows forces that return with bytes before them
  not on the disk: on ext4-dj, a failure reported one fsync late
  (section 3.4); on ext4 and xfs, a force after a failed one (sections
  3.1, 3.3), which BergDB makes only at a restart or after an
  interrupt; and on ext4, a metadata fault that no fsync reports
  (section 3.5).
* **Sentence 2**, after a crash the bytes after the last returned force
  are arbitrary, at most one append long. The failed append's block on
  ext4 is such bytes (section 3.2), within one append, as long as no
  later force returns for the file. It can lie before written bytes of
  the same append: a hole, which today's start does not handle (section
  3.2) and which 035-03, section 2.5, would take as the stream's end
  ("also where valid records follow it"). After a restart that read
  the bytes from the cache (section 3.3) they are no longer after the
  last returned force.
* **Sentence 3**, a failed force means that the storage has failed: the
  database stops and does not force again. The code does both (section
  3.1), except for the interrupt (section 3.7); the paper supports both
  (paper, 2; 5, #7; 7). It also shows that they are not enough: what
  the next start reads depends on the file system and on the cache
  (section 3.3), and a failure can be reported late (section 3.4) or
  not at all (section 3.5).
* **The paper's own sentence** (paper, 7): after a failed fsync the
  data may have been persisted "partially, completely, or not at all".
  On ext4 and xfs, what the operating system returns for them differs
  from the disk until the pages leave the cache.

### 3.10. Testing with faults below the file system

* **The paper** (paper, 4.1; 5, #4, #9). File systems' fault tests stop
  soon after the fault; applications test recovery by mocking return
  codes or by crashes; neither exercises a file system that has met a
  fault and goes on. CuttleFS takes the three reactions of Table 1 (Q4,
  Q5, Q6) as settings; the paper's code is public (paper, 7).
* **BergDB, read in the code.** `FileStreamIo` is the persistence
  boundary through which tests replace the file operations (its
  Javadoc). `StorageFaultTester` throws at each call; its `forceFile()`
  calls no real force and throws in its place, so the operating system
  later writes the bytes and the cache and the disk agree.
  `FileStreamPowerLossTester` models forced and volatile bytes and
  durable names, and a failed file or directory force, with images of
  a power loss. Neither has a state in which the operating system
  returns bytes that the disk does not hold, and loses them later.
* **Status.** Open (section 5, question 9); 035-03, section 2.4, step
  2, proposes a test provider at this level.


## 4. BergDB's forces, mapped to the paper

Every force in the code that ships (`java/src`, its test classes left
out), on `main` at `203ba91d`, found by a search for `force(` and
`forceDirectory`, with what the code does when the force throws an
`IOException`. The stream's forces go through `FileStreamIo`:
`forceFile()` is `FileChannel.force(true)` on the writer's handle
(lines 61 to 65), `forceDirectory()` a channel opened for reading on
the directory and forced (lines 75 to 79). `Util` has its own: a file
force in `writeFileDurablyOnce()` (line 681) and a directory force
(line 719). In every case below: no force again, except after a
`ClosedByInterruptException` (section 3.7). "Paper" names what the
paper says of the force, or that it does not cover it.

### 4.1. APPEND

* **Where.** `DbFile.append()` (line 2375), with per-append forcing on,
  the default: at most `WRITE_MAX` (5 MB) a write, then one force
  (line 2419).
* **On failure.** `ioException` set (line 2429); `fileLength` not
  advanced; `FileStream.append()` throws; `BufferedStream` publishes
  nothing and stops; the storage fails; D1 stays; a sync() throws and
  the database fails (section 3.1). Nothing more is written to the
  file. The bytes of the failed append are in the file, its length
  past the stream's length; a later start sees them as the stream's
  tail.
* **Could it report durable what is not?** Not the failed append, in
  the process that met the failure. Yes after a restart that reads the
  cache (section 3.3), and on ext4-dj for an earlier append whose force
  returned (section 3.4).
* **Paper.** w_ma; Table 1; Table 2's logs.

### 4.2. OPEN at a start, and the directory

* **Where.** `openForRw()` (line 1912) for the last file, from the
  constructor (`createDbFileObjects()`): the file opened "rw", the
  zeros at its end counted, the file forced (`OPEN`, line 1932), the
  directory forced (line 1933).
* **On failure.** `ioException` set, the handles closed (lines 1942 to
  1962), the constructor throws after `closeAfterFailedOpen()`, which
  releases the lock: the start fails, nothing written.
* **Could a restart read what is not on disk?** Yes, on ext4 and xfs
  after a failed force (section 3.3): this force is the start's only
  check of the earlier writes, and by the paper it finds clean pages.
* **Paper.** A force through a new descriptor, and a directory force:
  not studied (section 2).

### 4.3. OPEN of a new file, and the directory

* **Where.** `newFile()` (line 1762): the last file's `SWITCH` (section
  4.4) and the close of its writer, then `openForRw()` for the new
  file: created, forced (`OPEN`), the directory forced.
* **On failure.** `ioException` set, the new file's handles closed; the
  append that needed the file throws; the storage and the database
  fail. The new file can stay in the directory, empty, its name durable
  or not.
* **Paper.** A directory force: not studied.

### 4.4. SWITCH

* **Where.** `newFile()`, `forceWritten(SWITCH)` (line 1770). With
  per-append forcing on it returns at once, as the file is forced
  (`forcedLength == fileLength`, line 2332); with forcing off it forces
  what the file has not.
* **On failure.** `ioException` set (line 2338); the new file is not
  made; the append throws.
* **Paper.** Section 3.8 for forcing off.

### 4.5. CUT, and the directory after the deletes

* **Where.** The cut's thread, `runCuts()` (line 894): `forceTo()`
  (line 951), `forceWritten(CUT)` on the last file, a no-op with
  forcing on; then the batch's deletes; then one directory force (line
  924).
* **On failure.** `ioException` set (line 926); the thread ends; the
  deletes made stay; the next call of the stream throws, and the
  database fails. A power loss after it is 028-66's case, a gap that
  the open takes.
* **Paper.** A directory force after unlinks: not studied.

### 4.6. ZERO_TAIL

* **Where.** `DbFile.cutZeroTail()` (line 2359): the truncation of the
  zeros that the open left out, then a force, at the first append or a
  cut that deletes files (028-60).
* **On failure.** `ioException` set (line 2364); the file keeps the
  zeros or a part of them, which the next open leaves out again (the
  method's Javadoc).
* **Paper.** A truncate and its fsync after a fault: not studied.

### 4.7. CLOSE

* **Where.** `FileStream.close()` (line 634): `forceWritten(CLOSE)`
  (line 642), only if the stream has not failed; a no-op with forcing
  on.
* **On failure.** `close()` still closes every handle and releases the
  lock, then throws the failure.
* **Paper.** Section 3.8 for forcing off.

### 4.8. The directories at the open

* **Where.** `createDirIfNeeded()` (line 997): for a directory that
  exists, its parent forced (line 1014); for one it makes, each new
  directory and its parent (lines 1038 to 1044).
* **On failure.** The constructor throws; nothing of the stream is
  opened.
* **Paper.** A directory force: not studied.

### 4.9. created.txt

* **Where.** `Util.writeFileDurablyOnce()` (line 670): the text written
  to `created.txt.tmp`, forced (line 681), moved over `created.txt`
  with `ATOMIC_MOVE`, the directory forced; from `Db.writeCreatedTxt()`
  (line 2322), at the end of a start that creates the database and,
  for a missing file, at a later start (`writeCreatedTxtIfMissing()`,
  line 1968).
  `Util.deleteFileDurably()` (line 695): `created.txt` deleted and the
  directory forced, before a creation's first byte.
* **On failure.** The `IOException` goes up as a `StreamIoException`
  (`Db`, lines 2299 and 2339): the start throws. A failed file force
  leaves `created.txt` as it was and the `.tmp` file beside it, which
  the next write replaces. After an interrupt the whole write is made
  again (`writeFileDurably()`), not only the force.
* **Paper.** The file force is w_su's or w_ma's case for a small new
  file; the rename and the directory force after it are not studied.

### 4.10. What is not forced

* `bergdb.lock`: written once with a `FileOutputStream` when it is
  made, never forced (`lockDir()`); it holds text for people and the
  lock (005-63).
* `OneFileStream`: never forces; "Good for testing" (its Javadoc).
  `MemoryStream`: memory only.
* `deleteAllFiles()` (line 1718): a directory force after each delete,
  failure kept as `ioException`; called only by `seekFirstPos()`, which
  is for `FileStream`'s own tests (its Javadoc).


## 5. Open questions for 035-03

Each is a question that the paper does not settle for BergDB.

1. **A start after a failed force, without a restart of the machine.**
   On ext4 and xfs it reads the failed append from the page cache and
   takes it, and the blocks read otherwise later (section 3.3). Is it in
   the fault model, and what do the contract and `Database`'s Javadoc
   ("end its process"; "as after a crash") say a user does after a
   failed force?
2. **A storage that reports a failure late.** On ext4-dj a force returns
   for bytes whose write fails later (section 3.4). Is such a storage
   in the model, and does sentence 1 then hold only for storages that
   report a failure at the force that covers the bytes?
3. **A force through a new descriptor.** Does an fsync through a
   descriptor opened after a failed write-back (the start's `OPEN`
   force) report the failure? Not in the paper; a probe on s1 with an
   injected fault (a device-mapper target, as the paper's) would show
   it for Linux 7.0.0 and ext4.
4. **The interrupt.** Can an error of the system call during an
   interrupted force reach `FileStream` as a
   `ClosedByInterruptException`, which `DbFile.force()` answers with a
   second force that returns (section 3.7)? The JDK's, not read here.
5. **A failed block within an append on ext4.** It holds "the
   original block contents" and can lie anywhere in the append
   (section 3.2): at the end, zeros (cut, 028-60) or other bytes
   (refused, 028-67, or taken in 028-78's case); before written bytes
   of the append, a hole that recovery does not handle (005-83). Which
   of these does the fault model expect, and whose bytes can they
   be?
6. **Forcing off.** When does BergDB hear of a failed write-back that
   no force started, and what does a sync() that meant "written"
   promise after one (section 3.8)?
7. **The kernel of today.** Table 1 is of Linux 5.2.11. Are its answers
   the same on s1's Linux 7.0.0, ext4 with its options (035-01, section
   5)?
8. **Other systems.** What a failed `F_FULLFSYNC` leaves on APFS, and
   what a failed force leaves on Windows and Android, is measured
   nowhere; 035's scope puts Windows and Android later.
9. **A test of a failed force.** Does 035-03's test provider (section
   2.4, step 2) take the paper's three reactions to a failed force:
   pages clean with the new bytes, reverted, or the failure one force
   late, with a restart that reads the cache and a later read of the
   disk (section 3.10)?
10. **The documented promises.** `Database`'s "Transactions that a
    sync() has returned for are safe" and "a failed transaction is
    there if it was written before the failure" rest on the storage
    reporting a failure at its force and on a start reading the disk:
    does the contract state those assumptions (sections 3.3, 3.4)?


## Log

2026-11-30. Created at Frans's request (035-03, the second reading of
the storage model's review in release 2026.7, after 035-04). The paper
read in full; the code read on `main` at `203ba91d`, not run. Sections
1 to 5: the paper in brief, its limits, ten findings with BergDB's
evidence and status, BergDB's forces mapped to the paper, and ten open
questions.
