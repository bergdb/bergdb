# 035-04. A reading of Pillai et al., OSDI 2014: what file systems keep after a crash

Created 2026-11-30 by Frans Lundberg. Status: open.

A reading of one paper for 035-03, at Frans's direction (2026-11-30):
what the paper finds, and for each finding what it means for BergDB's
code and assumptions as they are on `main` at `eff61a2e`, with the
evidence. Frans named the paper the first to read before he decides on
the contract (035-03, section 2.1). This is not a decision: it
recommends no option of 028-77 or 028-78 and proposes no storage
model. Where the paper does not settle a question for BergDB, the
question is listed in section 5. On 2026-11-30 Frans decided that the
storage model is part of release 2026.7 (031), and asked for this
reading as its first step.

The paper: Thanumalayan Sankaranarayana Pillai, Vijay Chidambaram,
Ramnatthan Alagappan, Samer Al-Kiswany, Andrea C. Arpaci-Dusseau, Remzi
H. Arpaci-Dusseau, "All File Systems Are Not Created Equal: On the
Complexity of Crafting Crash-Consistent Applications", 11th USENIX
Symposium on Operating Systems Design and Implementation (OSDI '14),
2014, pages 433 to 448;
<https://www.usenix.org/system/files/conference/osdi14/osdi14-paper-pillai.pdf>.
Read in full on 2026-11-30; its PDF is not kept in the repository. Its
sections and tables are cited as "paper, 2.2" and "paper, Table 1".

Short names of the paper's file-system configurations used below: ext3-wb
and ext4-wb for the writeback modes of ext3 and ext4 (data=writeback),
ext3-o and ext4-o for the ordered modes (data=ordered, the default),
ext3-dj and ext4-dj for data journaling, ext4-nodelalloc for ext4-o
without delayed allocation, xfs-wsync for xfs mounted with wsync.


## 1. The paper in brief

### 1.1. What it asks

* **Two questions** (paper, 1): which behaviours of file systems matter
  to an application's consistency after a crash, its "persistence
  properties"; and whether applications' update protocols are correct
  under them.
* **Two kinds of property** (paper, 2.1). Atomicity: does a system
  call's update reach the disk whole or in parts? For an append, a
  failure of *size-atomicity* leaves the file's new size with garbage in
  it; a failure of *content-atomicity* leaves only part of the data
  written. Ordering: can a system call be persisted after a later one?
* **Operations** (paper, 2.2): file overwrite, file append, and
  directory operations (rename, link, unlink, mkdir and so on).

### 1.2. How it measures

* **BOB, the Block Order Breaker** (paper, 2.2). It runs a workload
  that stresses one property, records the block I/O, writes subsets and
  reorderings of the blocks to a disk image (disk barriers obeyed), runs
  the file system's recovery and checks the property. It can show that
  a property does not hold, never that it holds; it tests simple
  reorderings and every prefix of the block trace. Six Linux file
  systems in 16 configurations: ext2, ext2-sync, ext3 (wb, o, dj), ext4
  (wb, o, nodelalloc, dj), btrfs, xfs, xfs-wsync, reiserfs (nolog,
  writeback, ordered, datajournal).
* **ALICE, the Application-Level Intelligent Crash Explorer** (paper,
  3). It records an application's system calls during a workload, turns
  them into logical operations (overwrite, append, truncate, link,
  unlink, rename, print) and these into micro-operations on files and
  directories (`write_block`, `change_file_size`, `create_dir_entry`,
  `delete_dir_entry`, `stdout`). An *Abstract Persistence Model* (APM)
  says which micro-operations may reach the disk without which others;
  ALICE builds the crash states that the APM allows and runs the user's
  checker on each.
* **The default APM** (paper, 3.2.2, Table 2), deliberately weak, to
  find what an application needs of any file system:
  * an append is, block by block, a change of the file's size, a write
    of random bytes into the new block and a write of the data; a
    truncate a change of size, random bytes and zeros; an overwrite a
    write of each block; an unlink deletes the directory entry and
    truncates the file if it was the last link; a rename deletes the
    destination's entry, creates it again and deletes the source's;
  * the only orders kept: every operation on a file or directory A
    before an fsync of A is persisted before every operation after that
    fsync; output to the terminal is persisted before every operation
    after it.
* **What ALICE explores** (paper, 3.3): every prefix of the system
  calls (atomicity across calls); intermediate states inside one call,
  appends with random blocks among them (atomicity within a call); and
  for each pair of calls, the later one persisted without the earlier
  (ordering). Its limits (paper, 3.6): it is not complete, needs a
  workload and a checker, serializes the calls of several threads, and
  does not model file attributes.

### 1.3. What it found

* **Persistence properties vary widely** among file systems and among
  configurations of one file system (paper, 2.3, Table 1). Section 3
  takes Table 1's rows one by one.
* **60 vulnerabilities in 11 applications** (paper, 4.3): LevelDB (two
  versions), GDBM, LMDB, SQLite, PostgreSQL, HSQLDB, Git, Mercurial,
  HDFS, ZooKeeper and VMware Player, in 34 configurations; 156 dynamic
  vulnerabilities, failures in more than 4,000 crash states.
* **By kind** (paper, Table 3(a)): atomicity across system calls 6;
  atomicity within a call: appends and truncates 4, single-block
  overwrites 3, renames and unlinks 9; ordering: safe file flush 6,
  safe renames 3, other 18; durability: safe file flush 5, other 7. The
  kinds add up to more than 60, as one source line can show several.
* **By consequence** (paper, Table 3(b)): silent errors 5, data loss
  12, cannot open 25, failed reads and writes 17, other 9.
* **On real file systems** (paper, 4.5, Table 3(c)), with an APM of
  each: ext3-wb 16, ext3-o 12, ext3-dj 10, ext4-o 17, btrfs 31. About
  half of the vulnerabilities show on file systems in use; some only
  under the weak default APM, so on future file systems.
* **ext3-fast** (paper, 4.6): a hypothetical variant of ext3, modelled
  in ALICE, not built: an fsync of a file persists only that file and
  what it depends on, other operations stay in order. The applications'
  vulnerabilities of ordering do not show under it.

### 1.4. Its conclusions

* Applications are extremely vulnerable to calls persisted out of
  order (27 vulnerabilities). File systems should consider order
  between system calls, and atomicity within a call in specific cases;
  atomicity across calls has minor consequences (paper, 4.4.3,
  4.4.5).
* Asking applications to fsync a new file's directory as well causes
  failures; most applications force some, not all, of what durability
  needs (paper, 4.4.4, 4.4.5).
* Recovery code is rarely run and poorly tested; recovery tools can
  make damage worse; developers often doubt that the storage honours
  fsync; documentation of guarantees is unclear (paper, 4.7).
* Testing an application on a few file systems does not show its
  vulnerabilities (paper, 4.5); an abstract model, as ALICE's, does
  (paper, 6).


## 2. Its limits for BergDB

* **2014, Linux only.** Six Linux file systems of their time. No APFS
  or HFS+ (macOS, F53's file system), no F2FS (Android), no ZFS, NTFS
  or exFAT. Nothing in the paper describes F53; s1's ext4, mounted
  without a data= option (035-01, section 5), is ext4's default, the
  paper's ext4-o, as far as the kernel's behaviour has not changed
  since.
* **A crash of the system, not of the process.** BOB and ALICE build
  the disk as a power loss or a crash of the operating system leaves
  it. A crash of the process appears only as a cut between system calls:
  the paper calls atomicity across calls the class exposed "via process
  crashes" (paper, 4.4.1). 035-01 and 035-02 found that on APFS a kill
  cuts inside one `write()` and leaves zeros or a deleted file's bytes
  within the length: outside the paper's model of a process crash.
* **A device that honours flushes.** BOB obeys barriers, and ALICE's
  APM persists what an fsync covered. Neither models a device that
  loses flushed data, a volatile cache that ignores a flush, or a
  failed fsync and what follows it.
* **Counterexamples, not proofs.** A property that Table 1 does not
  mark is one that BOB found no counterexample to, not one shown to
  hold (paper, 2.2).
* **Other protocols than BergDB's.** The applications studied update
  files in place, rename files into place and keep logs beside data
  files. BergDB's stream is a log only: it appends, forces, creates
  files and deletes whole ones (section 4). The paper's classes of
  renames, safe renames and overwrites are of operations that BergDB
  does not make on its stream files; its operations across files are
  each made after a force (section 3.4).


## 3. The findings, and what they mean for BergDB

### 3.1. An append is not size-atomic on some file systems

* **The paper** (paper, 2.2.1, Table 1). Appending a single sector or
  a single block requires the inode and the data block to be updated
  together. A crash can leave the new size with garbage in the new part
  on ext2, ext3-wb, ext4-wb and reiserfs-writeback (a single sector),
  and on ext2, ext2-sync, ext3-wb, ext4-wb, reiserfs-nolog and
  reiserfs-writeback (a single block). On the ordered and journaled
  modes, btrfs and xfs, BOB found no such state. Three applications need
  appends to be content-atomic (HSQLDB, LevelDB 1.15, Mercurial);
  filling the appended part with zeros in place of garbage still makes
  them fail (paper, 4.4.2). In LevelDB, garbage in the appended part of
  its log gave the user an error on a key that should not exist (paper,
  4.2.1).
* **BergDB.** `FileStream`'s append writes at the file's end and forces
  (section 4.1). BergDB does not rely on an append being atomic: what
  a crash leaves of the append not yet forced is the stream's tail, and
  the start handles three kinds of tail:
  * a prefix, recovered as a cut record by appending (014-01, section
    7; 027-11, section 1.3);
  * zeros of at most 8 MB at the end of the last file, left out at the
    open and cut at the first append (028-60, part 2;
    `FileStream.zeroTailLength()`, line 1997; `ZERO_TAIL_MAX`, line 311);
  * other bytes, refused before anything is written, with the
    position P and the way out (028-67, C1 and C3;
    `RecoverableStream.walkTail()`, line 524; `BadTailException`).
* **What the paper adds.** The garbage tail, the third kind, is
  measured here on Linux after a crash of the system, on the writeback
  modes and ext2. Until now BergDB had seen other bytes only after a
  kill, on APFS RAM disks and disk images (035-02, section 7). On those
  modes a power loss can give the third kind; the paper does not say
  whose bytes the garbage holds (section 3.9).
* **Status.** Covered by refusal (C1, C3) and by the zero cut; whether
  a start may cut such a tail is open (028-67's C2, held for 028-77).
  `Database`'s Javadoc ("What a crash keeps", line 118) already names
  "a file system that writes a file's length before its data" among the
  causes of a refused tail.

### 3.2. A multi-block append leaves a prefix on most file systems

* **The paper** (paper, 2.2.1, Table 1). No file system appends
  several blocks atomically: the row "multi-block append/writes" is
  marked on all 16 configurations. But most keep a prefix: the row
  "multi-block prefix append" is marked only on ext2, ext2-sync,
  ext3-wb, ext4-wb, reiserfs-nolog and reiserfs-writeback. On ext3-o,
  ext3-dj, ext4-o, ext4-nodelalloc, ext4-dj, btrfs, xfs, xfs-wsync,
  reiserfs-ordered and reiserfs-datajournal BOB found only prefixes:
  "some prefix of the data written (e.g., the first 10 blocks of a
  larger append) will be appended atomically". The delayed allocation of
  ext4-o grows the file's size only when the data are on the disk
  (paper, 4.4.2).
* **BergDB.** This row is 014-01's prefix interruption (section 7),
  the contract of 2026.3 (`AppendOnlyStream`, "CRASHES", lines 16 to
  36): after a crash the stream is a prefix of what was appended, at
  least up to what was forced. The paper's rows say on which Linux
  configurations BOB found only prefixes after a crash, and on which it
  found other states: on the six where the row is marked, the contract
  asks more of the storage than BOB found the storage to give. 035-03,
  section 2.8, named this row; Table 1 confirms it.
* **Status.** The contract relies on it. The paper covers Linux; APFS
  and HFS+ after a power loss are not measured anywhere (035's scope).

### 3.3. Appends to one file are persisted in order on the default modes

* **The paper** (paper, 2.2.2, Table 1). The row "Append → Append (same
  file)" is marked on ext2, ext3-wb, ext4-wb, reiserfs-nolog and
  reiserfs-writeback; "even with delayed allocation, successive appends
  to the same file are persisted in order". The data journaling modes
  and ext2-sync persist every tested operation in order.
* **BergDB.** With hard sync, the default, an append is forced before it
  returns, so two appends are ordered by a force, not by the file
  system. Within one append the order of its writes matters: an append
  of more than 5 MB is written in pieces of `WRITE_MAX` (line 322),
  one `write()` after another, then forced once (`DbFile.append()`,
  lines 2412 to 2419). The Pub API's appends come from `BufferedStream`,
  at most half its buffer (`flushToStream()`, line 478), 5 MB with the
  default buffer of 10 MB: one write. The Core API takes larger buffers
  (`DbBuilder.stream`), and then several writes before one force.
* **With per-append forcing off** (`FileStream(dir, false)`, the Core
  API only; the Pub API uses `new FileStream(dir)`,
  `DatabaseBuilderImp`, line 390), many appends are in flight, and
  `FileStream`'s Javadoc names the limit: the system may write the
  unforced tail out of order, and a power loss can leave a hole that
  recovery does not handle (005-83; 014-01). The paper's rows confirm
  it for the writeback modes and ext2, and found no such hole on the
  ordered modes, btrfs and xfs.
* **`Database`'s Javadoc** (lines 102 to 104) says that the file
  storage "relies on a file system that keeps a file's appends in order,
  as common ones do" (014-01, section 7, 4 (c)). Table 1 names them:
  the default modes of ext3 and ext4, btrfs and xfs keep that order in
  BOB's tests; ext2, ext3-wb, ext4-wb and reiserfs without ordered or
  journaled data do not.
* **Status.** Relied on within one append of several writes, and with
  forcing off; not tested on APFS by anyone.

### 3.4. Order across files and with directory operations is not kept

* **The paper** (paper, 2.2.2, Table 1). The row "Append → Any op" is
  marked on ext2, ext3-wb, ext4-wb, ext4-o (delayed allocation), btrfs,
  xfs, reiserfs-nolog and reiserfs-writeback: an append can reach the
  disk after a later operation on another file or a directory. "Dir op →
  Any op" is marked on ext2, btrfs and reiserfs-nolog: btrfs and ext2
  reorder directory operations freely. "Overwrite → Any op" is marked
  on 11 of the 16. Ordering is the largest class of application
  vulnerabilities, 27 of 60 (paper, 4.4.3), and btrfs exposed the most,
  31, as it persists operations out of order (paper, 4.5).
* **BergDB.** `FileStream` orders each step that needs an order across
  files with a force, also with per-append forcing off
  (`FileStreamIo.Force`'s Javadoc):
  * before a new file, the last file is forced (`SWITCH`, `newFile()`,
    line 1770), so that no file but the last is short, which the open
    refuses (`checkDbFiles()`, line 1420);
  * a new file and its directory are forced before the file takes
    appends (`OPEN` and `forceDirectory`, `openForRw()`, lines 1932 and
    1933);
  * before a batch of deletes, the last file is forced up to the
    stream's length at the cut (`CUT`, `forceTo()`, line 951, from
    `runCuts()`, line 894), so that the record of the cut is durable
    before any file it removes is gone (027-14, "A gap in the files");
  * no order among the deletes of a batch is assumed: a power loss may
    keep any subset, and the open takes the files after the last gap as
    the stream (028-66).
* **What the paper adds.** BergDB's protocol needs no ordering
  property of Table 1 between files: each order it needs is made by an
  fsync, which the default APM keeps (paper, Table 2(b)). Its stream
  files are named in a fixed sequence and never renamed, so the
  "[Append, rename]" and "O_TRUNC" rows do not apply.
* **Status.** Covered by design; checked at the stream level by
  `FileStreamPowerLossTester` (unordered and partial deletes, every
  subset of a batch) and on the system calls by
  `java/stress/flush-order.sh` (section 3.7). Not run on btrfs or xfs.

### 3.5. Overwrites and the atomicity of a sector

* **The paper** (paper, 2.2.1, 4.4.2). A single sector is overwritten
  atomically on every tested file system, in some configurations
  because the disk writes a sector atomically; this need not hold on
  storage that is atomic only at a smaller size (eight bytes on
  phase-change memory). A single block is overwritten atomically only
  with data journaling or copy-on-write.
  LMDB, PostgreSQL and ZooKeeper need small writes, below 200 bytes, to
  be atomic. No application was found to need multi-block overwrites to
  be atomic: applications log first, by appends, and then overwrite,
  and they "overlook the presence of garbage content in the log".
* **BergDB.** No stream byte is overwritten, with one exception: after
  the truncation of a zero tail, the first append writes where the zeros
  were (section 3.8). A meta block, 128 bytes every 200,000 bytes, is
  written as part of an append, not in place, and is checked by its own
  fields: the magic bytes, the version, its own position, the database's
  ID and the last byte 10 (`MetaBlock`, format v156, lines 14 to 40).
  BergDB does not rely on sector atomicity.
* **Status.** Not relied on. The paper's warning about logs is BergDB's
  case: the stream is the log, and its tail is what 028-60 and 028-67
  check (section 3.1).

### 3.6. Directory operations: create, unlink, rename

* **The paper** (paper, 2.2.1, 4.4.2, Table 1). Directory operations
  (rename, link) are atomic on the file systems that journal or copy on
  write; the row "directory op" is marked on ext2, ext2-sync and
  reiserfs-nolog. In the default APM an unlink deletes the directory
  entry and truncates the file, as two micro-operations (paper, Table
  2(a)). Atomicity of renames and unlinks is 9 of the 60
  vulnerabilities; non-atomic unlinks affected only HSQLDB, which
  renames with unlinks; no application was affected by non-atomic
  truncates.
* **BergDB, create.** A new stream file is created by
  `RandomAccessFile(file, "rw")` (`FileStreamIo.open()`), forced, and its
  directory forced (section 3.4); `newFile()` fails if the file is there
  with bytes in it.
* **BergDB, unlink.** A cut deletes whole files with `File.delete()`
  (`DbFile.delete()`, line 2150; `FileStreamIo.delete()`), a batch at a
  time, the directory forced once after it (`runCuts()`, line 924).
  BergDB's argument for a gap (028-66) and its power-loss model
  (`FileStreamPowerLossTester.modelDelete()`, line 347) take a delete
  as all or nothing: the file whole, or gone. Under the paper's default
  APM, and on ext2 and reiserfs-nolog by Table 1, a delete can also
  leave the file's entry with the file truncated. What a start does
  then, by the code: a file before the last whose length is not a
  multiple of 100,000 is refused (`checkDbFiles()`, "Bad size of
  file"); one cut to a multiple of 100,000 lies before a gap, and is
  refused if it holds no whole meta block, as a file of 0 bytes
  (`RecoverableStream.leftoverProblem()`, line 944), else checked by
  its first block and deleted at the next cut (028-66). The refusals
  leave the files unchanged; none gives wrong data. Not tested.
* **BergDB, rename.** No stream file is renamed (`FileStream`'s
  Javadoc, "A backup by a copy of the files"; the field
  `renameAsDelete` is never set true). The one file that BergDB writes
  by rename is `created.txt`, since 028-88 (2026-11-28): written to
  `created.txt.tmp`, forced, moved with `ATOMIC_MOVE` and the directory
  forced (`Util.writeFileDurablyOnce()`, lines 670 to 687;
  `Db.writeCreatedTxt()`, line 2322): the fsync before the rename that
  the paper's "safe rename" class lacks (paper, 4.4.3). Until 028-88
  the file was written with no force, which a crash could leave empty
  or cut; a start writes it again when it names no ID
  (`Db.writeCreatedTxtIfMissing()`).
* **Status.** Create and rename covered; a non-atomic delete is outside
  BergDB's model and leads to a refused start; open (section 5).

### 3.7. An fsync of a file does not make its name durable

* **The paper** (paper, 4.4.3, 4.4.4, 4.3). An fsync of a file does not
  persist its directory entry ("safe file flush"). Seven applications
  lost durability; six of them need fsyncs of directories that they do
  not make. Of the five vulnerabilities that developers acted on, three
  were a missing fsync of the parent directory after a file was created
  and forced. The developers of HDFS and ZooKeeper said that such an
  fsync is not easily made in Java.
* **BergDB.** It forces the directory after it creates a stream file
  (`openForRw()`, line 1933), after each batch of deletes (`runCuts()`,
  line 924), after `created.txt`'s rename, and, when it creates the
  database's directory, each new directory and its parent
  (`createDirIfNeeded()`, line 997). In Java it does so by opening the
  directory as a channel and forcing it
  (`FileStreamIo.forceDirectory()`, lines 75 to 79;
  `Util.forceDirectory()`): a JDK behaviour, not specified by Java. A
  file is forced with `FileChannel.force(true)`
  (`FileStreamIo.forceFile()`, lines 61 to 65): on macOS the JDK calls
  `F_FULLFSYNC`, on Linux `fsync`. 011-07 ("Native force audit",
  2026-10-14) traced the calls on macOS (APFS, Homebrew OpenJDK 27):
  `F_FULLFSYNC` for files and for directories, no weaker fallback; and on
  a Linux VM: `fsync`. The audit is `java/stress/flush-order.sh`, run
  by hand: no gate script runs it (`before-commit.sh`, `night.sh`,
  `week.sh`, the level scripts).
* **Status.** Covered on macOS and Linux as of 2026-10-14. Windows,
  where a directory may not open as a channel, is not tested (035's
  scope: later). Whether the audit runs again for a new JDK or OS is
  open (section 5).

### 3.8. Truncation

* **The paper** (paper, Table 2(a), 4.4.2). In the default APM a
  truncate is, block by block, a change of size and writes of random
  bytes and zeros: not atomic, and ordered with later operations only
  by an fsync of the file. No application was affected by non-atomic
  truncates. The rows on O_TRUNC are about a file opened with that flag
  and then appended to.
* **BergDB.** One truncation: at the first append after an open that
  left a tail of zeros out of the stream, `DbFile.cutZeroTail()` (line
  2359) truncates the last file where the zeros begin
  (`FileStreamIo.truncate()`, `RandomAccessFile.setLength()`) and forces
  it (`ZERO_TAIL`), also with per-append forcing off, and only then
  writes (`DbFile.append()`, line 2375); a cut that deletes files does
  the same first (`pretruncate()`, line 815). It shrinks the file. Under
  the default APM's one ordering rule, the force puts the new size on
  the disk before the append that follows; a crash before the force
  returns leaves the old zeros or the shorter file, and the next open
  leaves zeros out again. `FileStreamPowerLossTester`'s model
  (`ModelIo`) overrides no `truncate()`: it keeps no crash image at the
  truncation itself.
* **Status.** Relies only on the force after the truncation, which the
  default APM gives. Whether a start may rewrite the tail at all is
  028-77's question, not the paper's.

### 3.9. The default APM as a model of the tail that is not forced

* **The paper** (paper, 3.2.2, Table 2). ALICE's default model
  persists everything before an fsync of a file before anything after
  it; an append not yet covered by an fsync may reach the disk in any
  part, with its new size and random bytes in blocks that its data did
  not reach. By Table 2's micro-operations, a file's size after a crash
  is one that a `change_file_size` of an operation set, so an append
  does not leave the file longer than its end. Several appends not yet
  forced can each be partial, in any combination.
* **Beside 035-03's candidate** (section 2.1):
  * sentence 1, every byte before a force that has returned stays as
    written, is the APM's ordering rule, for a file and, with an fsync
    of the directory, for its name;
  * sentence 2, the bytes after the last returned force are arbitrary
    and at most one append long: the APM allows arbitrary bytes there;
    the bound of one append comes from BergDB, not from the file system:
    with hard sync `FileStream.append()` returns after the force, and
    appends are made one at a time (`AppendOnlyStream`, "CONCURRENCY",
    lines 38 to 47; `DbFile.append()` is synchronized). With forcing off
    the bytes not forced reach back to the last `SWITCH`, `CUT` or
    `CLOSE` force;
  * the added assumption of 035-03, section 2.3, that a crash does not
    leave a file longer than the append asked for, holds in the APM;
    Table 1 has no row for it;
  * sentence 3, a failed force, is outside the paper.
* **"Random" is not "whose".** The APM's random bytes model blocks not
  yet written; the paper says garbage and does not say whose bytes they
  are. 035-02 found a deleted file's bytes after a kill on APFS RAM
  disks and disk images; a crash on a writeback mode may show the
  previous contents of the blocks that the file got. 028-78's case needs
  those bytes to be a deleted copy of the database's own later history;
  the paper neither shows nor excludes it.
* **Status.** The paper does not decide the contract. It gives a
  published model of a crash, the one with which ALICE found the 60
  vulnerabilities, under which the prefix of 014-01, section 7, holds
  only where the file system gives more than the model asks (section
  3.2).

### 3.10. The applications' failures, and BergDB's recovery

* **The paper** (paper, 4.2, 4.4.5, 4.7). The databases studied use
  write-ahead logs, shadow paging (LMDB) or update by rename (HSQLDB in
  part). Their recovery code is "poorly written, untested", "infrequently
  executed and insufficiently tested": LevelDB's recovery did not handle
  garbage in its log, and its repair tool can damage a store further;
  HSQLDB and Git lose data that could be recovered. Documentation of
  guarantees is unclear: the default journal of SQLite does not give the
  durability its documentation suggests, nor does GDBM's `GDBM_SYNC`
  flag.
* **BergDB.** The start's recovery runs at every start; the tail's
  cases are tested on constructed images and by real kills:
  `DbTesterTail` (028-67: zeros, another database's bytes, the stream's
  own older bytes, at every page), `FileStreamPowerLossTester` (prefix
  images, holes with forcing off, deletes in any subset), the kill and
  restart harness (`java/stress/kill-restart.sh`, in `night.sh` and
  `week.sh`), 035-01's and 035-02's kills on F53 and s1. A start that
  refuses writes nothing (028-70) and names P and the way out, a cut by
  a person (028-67, C1). The guarantee is documented in `Database`'s
  Javadoc ("What a crash keeps", lines 91 to 130), with its assumption
  of the file system.
* **Status.** Covered in kind. What the paper adds is a method: a
  model of the file system's crash states, applied to the
  application's own trace, finds what tests on one file system miss
  (paper, 4.5).

### 3.11. Testing on a few file systems does not find the vulnerabilities

* **The paper** (paper, 4.5). Some vulnerabilities show on all
  examined file systems, others on one; "testing applications on only a
  few file systems does not work". ALICE's answer is to check against a
  weak abstract model and then against a model of each file system.
* **BergDB.** 035 tests F53 (APFS, and HFS+ and APFS on disk images
  and RAM disks) and s1 (ext4), kills only; a power loss is tested on no
  machine (035-03, section 1). At the stream level, 035-03, section 2.4,
  step 2, proposes ALICE's approach on BergDB's own stream: a test
  provider that puts other bytes in place of the tail not forced. Part
  of it exists: `FileStreamPowerLossTester` keeps images of the forced
  bytes and the durable names, a prefix of the unforced tail
  (`partial_write`, line 238), holes with forcing off (`keepHole()`,
  line 254), and deletes in any subset; it keeps no image with random
  or stale bytes in the tail with forcing on, no delete that leaves a
  truncated file, and none at the truncation.
* **Status.** Open (section 5).

### 3.12. What an fsync covers, and what it costs

* **The paper** (paper, 3.2.2, 4.4.3, 4.6). In the default APM an fsync
  of a file orders only that file's operations; its directory entry
  needs an fsync of the directory. Real file systems give more: most
  persist the entries that a forced file depends on, and ext3-o
  persists every earlier operation at an fsync (paper, Table 3(d)). That
  costs time: an fsync of one byte took about 4 s after 250 MB were
  written to another file on the same ext3-o file system, and about 40
  ms with the two files on two partitions (paper, 4.6).
* **BergDB.** Only the last file can hold bytes not forced (`forceTo()`'s
  Javadoc, line 951), and each force is of one file, with the directory
  forced on its own where a name must be durable (section 3.7). So
  BergDB asks of an fsync no more than the default APM gives. Its cost
  is measured on F53: a directory force is a device flush of about 6 ms
  alone (`runCuts()`'s Javadoc). On a file system whose fsync persists
  every earlier operation, a force can also wait for other programs'
  writes to the same volume; the paper's figure is of ext3-o, not of
  APFS or of ext4.
* **Status.** The semantics: covered. The cost on a shared, busy
  volume is a question for 035's performance part, not for 035-03.


## 4. BergDB's file operations, mapped to the paper

What `FileStream` and the start do with the files, on `main` at
`eff61a2e`, each with the paper's properties that bear on it and what
BergDB assumes.

### 4.1. Append

* **What it does.** `FileStream.append()` (line 587) appends to the
  last file; `DbFile.append()` (line 2375) checks the file's length,
  seeks to its end and writes at most `WRITE_MAX`, 5 MB, a `write()`
  (`FileStreamIo.write()`, `RandomAccessFile.write`), then forces with
  hard sync. An append that reaches the file's size ends that file and
  goes on in a new one (`FileStream.append()`, lines 600 to 616): with
  hard sync each part is forced, and the new file is made between them
  (section 4.3). In the paper's terms it is the logical operation
  "append", one or more `write()` calls past the end of the file.
* **The paper's properties.** Single-block and single-sector append
  atomicity (section 3.1), multi-block prefix append (section 3.2),
  Append → Append on one file (section 3.3).
* **What BergDB assumes.** The bytes of an append whose force has
  returned are read back as written (`AppendOnlyStream`, "CRASHES").
  The bytes of the append in progress at a crash: a prefix (the
  contract), zeros at the end (cut, 028-60) or other bytes (refused,
  028-67).

### 4.2. Force

* **What it does.** `FileChannel.force(true)` on the writer's handle
  (`FileStreamIo.forceFile()`): `F_FULLFSYNC` on macOS, `fsync` on Linux
  (011-07). Reasons (`FileStreamIo.Force`): `APPEND` with hard sync;
  `OPEN` and `ZERO_TAIL` always; `SWITCH`, `CUT` and `CLOSE` with
  forcing off (with it on they find nothing unforced).
* **The paper's properties.** The default APM's ordering rule (section
  3.9). The paper treats fsync as honoured; it does not study fsync on
  macOS, where `fsync` does not flush the drive's cache and
  `F_FULLFSYNC` does (Apple's manual page, cited in 011-07).
* **What BergDB assumes.** A force that returns makes the file's bytes
  durable (014-01, section 7; R6 of 010-04). A force that fails fails
  the stream: `DbFile.forceWritten()` keeps the `IOException` as the
  stream's, `FileStream.append()` refuses after it
  (`checkIOException()`), `close()` makes no force after it, and
  `runCuts()` stops. `DbFile.force()` (line 2304) forces again only
  after a `ClosedByInterruptException`, with the file opened again. The
  paper does not study a failed fsync.

### 4.3. A new file

* **What it does.** `newFile()` (line 1762): forces the last file
  (`SWITCH`) and closes its writer; `openForRw()` (line 1912) creates
  the file, forces it (`OPEN`) and forces the directory, before the
  file takes appends; `newFile()` fails if the file is there with bytes
  in it.
* **The paper's properties.** Directory operation atomicity, safe file
  flush (section 3.7), Append → Any op and Dir op → Any op (section
  3.4).
* **What BergDB assumes.** After the directory's force, the new file's
  name is durable; the file before it is whole. The open checks that
  every file but the last is a multiple of 100,000 bytes and that each
  begins where the one before it ends, or after a gap
  (`checkDbFiles()`).

### 4.4. The delete of whole files

* **What it does.** `pretruncate()` (line 788) takes files off the
  stream; the cut's thread (`runCuts()`, line 894) forces the last file
  up to the cut's length (`forceTo()`, `CUT`), deletes a batch oldest
  first (`DbFile.delete()`) and forces the directory once. Never the
  last file. At a start, the files before a gap are deleted only after
  each one's first meta block is found to be the database's (028-66;
  `checkLeftovers()`).
* **The paper's properties.** Directory operation atomicity (ext2,
  ext2-sync, reiserfs-nolog marked); Dir op → Any op (ext2, btrfs,
  reiserfs-nolog marked); the APM's unlink of two micro-operations
  (section 3.6).
* **What BergDB assumes.** The record of the cut is durable before a
  delete (the `CUT` force); the deletes of a batch persist in any
  subset; each delete persists whole or not at all.

### 4.5. The truncation at a start's first append

* **What it does.** `DbFile.cutZeroTail()` (line 2359):
  `RandomAccessFile.setLength()` to the end of the stream's part of the
  last file, then a force (`ZERO_TAIL`), before the first append writes,
  or before a cut that deletes files (section 3.8).
* **The paper's properties.** Truncate atomicity (no application
  affected); the ordering rule of an fsync (section 3.9).
* **What BergDB assumes.** The force puts the truncation on the disk
  before the append after it; a crash before that leaves the zeros,
  which the next open leaves out again.

### 4.6. What a start reads at the tail

* **What it does.** `FileStream`'s open reads the last file backwards
  for a run of zeros (`zeroTailLength()`, up to 8 MB + 1 bytes);
  `RecoverableStream.recover()` (line 207) reads the last valid meta
  block, checks the files before a gap, walks the records from the one
  the block names to the end (`walkTail()`), and holds its writes until
  `Db.startInner()`'s last check (028-70); `DbStarter` reads the
  transactions from the startup position.
* **The paper's properties.** None directly: this is the "recovery
  code" of paper, 4.7. Its input is the crash state of sections 3.1 to
  3.3.
* **What BergDB assumes.** A tail is one of the three kinds of section
  3.1; a fourth kind (a hole with forcing off, damage of forced bytes,
  or bytes that pass every check) is outside the contract (R6).

### 4.7. The database's directory and created.txt

* **What it does.** `createDirIfNeeded()` creates the directory and
  forces each new directory and its parent; `bergdb.lock` is written
  once and only locked (005-63); `created.txt` is written by
  `Util.writeFileDurably()` (section 3.6).
* **The paper's properties.** Safe file flush and directory fsync
  (section 3.7); safe rename (section 3.6).
* **What BergDB assumes.** A rename with `ATOMIC_MOVE` is atomic on the
  file system; BOB found directory operations not atomic only on ext2,
  ext2-sync and reiserfs-nolog.


## 5. Open questions for 035-03

Each is a question that the paper does not settle for BergDB.

1. **Which Linux configurations does the contract cover?** On ext2,
   ext3-wb, ext4-wb and reiserfs without ordered or journaled data, BOB
   found appends that are not size-atomic and not prefixes (sections 3.1
   and 3.2): are they supported, with a tail of other bytes as an
   expected fault, or named as outside the contract?
2. **What does a power loss leave on APFS?** The paper has no macOS;
   035-01 and 035-02 measured kills only. A prefix, zeros, or a deleted
   file's bytes in an append not forced; and whether the file can be
   longer than the append asked for.
3. **A kill inside a system call.** The paper takes a process crash to
   cut between system calls; on APFS a kill cuts inside one `write()`
   (035-01). Which faults does a kill leave that a power loss does not,
   on each storage, now that the paper gives no row for them?
4. **Whose bytes is the garbage?** The paper says garbage; 028-78 needs
   it to be a deleted copy of the database's later bytes. Can a crash
   on a writeback mode give a file blocks of a file deleted seconds
   before, as APFS on a RAM disk did after a kill (035-02)?
5. **A delete that is not atomic.** The default APM, ext2 and
   reiserfs-nolog allow a delete to leave the file's entry with the file
   truncated; BergDB then refuses to start (section 3.6). In the fault
   model, or a stated limit?
6. **The bound of one append.** The arbitrary tail is at most one append
   because `FileStream` forces each append, not because of the file
   system; with forcing off it reaches back to the last forced file
   (section 3.9). Does the contract state the bound for each setting?
7. **Holes with forcing off.** The paper found appends to one file
   persisted out of order on the writeback modes and ext2, and not on
   the ordered modes, btrfs or xfs; recovery does not handle holes
   (005-83, 014-01). Is forcing off in the model or outside it?
8. **The native force audit.** `flush-order.sh` (011-07, 2026-10-14) is
   the only check that a force reaches `F_FULLFSYNC` and that the
   directory is forced; no gate runs it. When is it run again (a new
   JDK, a new macOS)?
9. **A failed force.** Outside the paper (035-03, section 2.1, sentence
   3). The stream fails at a failed force (section 4.2); a force again
   after an interrupt reopens the file: can it miss a write-back error
   that the interrupted force would have reported?
10. **A model test of BergDB's own trace.** `FileStreamPowerLossTester`
    is close to ALICE, with a model stronger than ALICE's default
    (prefixes only, with forcing on). Does 035-03's test provider
    (section 2.4, step 2) take the paper's default APM: random and
    stale bytes in the tail with forcing on, non-atomic deletes, the
    truncation?


## Log

2026-11-30. Created at Frans's request (035-03, a first step of the
storage model's review in release 2026.7). The paper read in full; the
code read on `main` at `eff61a2e`, not run. Sections 1 to 5: the paper
in brief, its limits, twelve findings with BergDB's evidence and status,
BergDB's file operations mapped to the paper, and ten open questions.
