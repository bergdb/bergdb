# 035-08. A reading of Mohan et al., OSDI 2018: what file systems lost after a successful fsync

Created 2026-11-30 by Frans Lundberg. Status: open.

A reading of one paper for 035-03, at Frans's direction (2026-11-30):
what the paper finds, and for each finding what it means for BergDB's
code and assumptions as they are on `main` at `203ba91d`, with the
evidence. After 035-04, the reading of Pillai et al. (OSDI 2014), Frans
asked for more readings of the same kind (2026-11-30); this is one.
035-04's paper builds crash states between persistence points and
found that only the bytes that a successful force covered are kept on
all its file systems; this paper tests that rule itself, at the
persistence points, and lists the bugs where it did not hold. This is
not a decision: it recommends no option of 028-77 or 028-78 and
proposes no storage model. Where the paper does not settle a question
for BergDB, the question is listed in section 6.

The paper: Jayashree Mohan, Ashlie Martinez, Soujanya Ponnapalli,
Pandian Raju, Vijay Chidambaram, "Finding Crash-Consistency Bugs with
Bounded Black-Box Crash Testing", 13th USENIX Symposium on Operating
Systems Design and Implementation (OSDI '18), October 2018, pages 33 to
50; <https://www.usenix.org/system/files/osdi18-mohan.pdf>. Read in
full on 2026-11-30, in the proceedings' version at that address (19
pages: a cover page and pages 33 to 50); its PDF is not kept in the
repository. Its sections, tables and figures are cited as "paper, 5.1"
and "paper, Table 5".

The paper shows the 10 new bugs and 6 of the 26 known ones in its
Tables 2 and 5 and its Figure 1, and mentions a few more in its text.
The full lists are in the tools' repository, which the paper cites as
its references 58 and 59: `reproducedBugs.md` (the 26 known bugs) and
`newBugs.md` (the 10 new ones, with their workloads), in
<https://github.com/utsaslab/crashmonkey>, read on 2026-11-30 at the
repository's last commit, `27ca57f8cf` of 2022-10-01; cited as "the
repository's list".

What is said of BergDB under **BergDB (code)** was read in the code on
`main` at `203ba91d`, not run; nothing of BergDB is taken from the
paper. What is the paper's, or its repository's, says so.


## 1. The paper in brief

### 1.1. What it asks

* **Crash consistency, widened to data** (paper, 2). A file system is
  crash consistent if it recovers to a correct state after a power loss
  or a kernel panic: its own structures consistent, and the files that
  were persisted before the crash neither lost nor damaged. The authors
  count a loss of persisted data as a bug, and the Linux file-system
  developers agree (paper, 2, references 15 and 56). Data and metadata
  that were not explicitly persisted are outside the definition: "file
  systems are allowed to lose such data in case of power loss".
* **Persistence points** (paper, 1, 3). A call of `fsync()`,
  `fdatasync()` or `sync`. Every one of the bugs studied involved a
  crash right after one: "unless a file or directory has been
  persisted, it cannot be expected to survive a crash".
* **POSIX and each file system** (paper, 2, 5.1). POSIX is vague: under
  it `fsync()` need not make data durable, and macOS requires
  `fcntl(F_FULLFSYNC)` for that. File systems give more than POSIX, and
  each gives its own: on ext4, persisting a new file persists its
  directory entry; many Linux file systems need no fsync of the parent
  directory for a new file. The authors asked each file system's
  developers what it aims to guarantee, and report only breaches of
  that.

### 1.2. The study of 26 bugs

* **Sources** (paper, 3, Table 1). Mailing lists and the
  crash-consistency tests of xfstests (26 of its 482 tests; paper, 1),
  from 2013 to 2018: 26 unique bugs, 28 counted by file system (two bugs
  are in two file systems): btrfs 24, F2FS 2, ext4 2, xfs none. Kernels
  3.12 to 4.16. Consequences: corruption 19, data inconsistency 6, a
  file system that cannot be mounted 3.
* **Small workloads** (paper, 3, Table 1). 24 of the 26 need three core
  operations or fewer on a new, empty file system (3 need one, 14 two,
  9 three); of the other two, one needed the caches dropped during the
  workload, one 3,000 hard links already there.
* **The operations** (paper, 3). The four most common are `write()`,
  `link()`, `unlink()` and `rename()`. Most bugs came from a name used
  again in several operations, or from writes to overlapping ranges of
  a file.
* **Hard to find** (paper, 3). A btrfs bug of hard links was in the code
  from 2008 and found in 2015; after its fix, the same bug was found
  through another code path four months later.

### 1.3. The method: B3, CrashMonkey and ACE

* **Bounded black-box crash testing, B3** (paper, 4). Workloads of file
  operations, generated exhaustively within bounds, run on an unchanged
  file system; a crash is simulated after each persistence point, never
  inside an operation; the recovered state is checked against what was
  persisted.
* **Why only at persistence points** (paper, 4.1). The file system's
  guarantees are undefined for a crash inside an operation, and its
  developers give bugs of data not explicitly persisted low priority,
  "sometimes not acknowledged as a bug"; and an operation of n block
  writes has 2^n crash states inside it, while the crash states after
  persistence points grow only linearly with the workload's
  operations.
* **CrashMonkey** (paper, 5.1, Figure 3). Two kernel modules (1,300
  lines of C) and user-space tools (4,800 lines of C++):
  * a wrapper block device, on which the file system is mounted,
    records every block request of the workload, its data and its
    metadata (sector number, size and flags); at each persistence point
    the workload inserts a checkpoint, an empty block request with a
    special flag;
  * an in-memory, copy-on-write block device keeps a snapshot of the
    file system from before the workload; a crash state is that
    snapshot with the recorded requests replayed, in order, up to a
    checkpoint: the device just after the persistence call completed;
  * at each persistence point an oracle is made as well: the file
    system unmounted cleanly, which completes what is pending;
  * the workload's calls of `open`, `close`, `fsync`, `fdatasync`,
    `rename`, `sync` and `msync` go through wrappers, so that
    CrashMonkey knows which files and directories were explicitly
    persisted at each point;
  * the AutoChecker mounts each crash state, lets the file system's own
    recovery run (`fsck` only if it cannot be mounted), compares each
    persisted file and directory with the oracle (its data, size, link
    count, block count), and then writes to them, to find one that can
    no longer be changed.
* **ACE, the Automatic Crash Explorer** (paper, 5.2, Figure 4, Table 3).
  2,500 lines of Python, 14 operations. Four phases: the operations (the
  skeleton), their arguments, the persistence points (optional after
  each operation, always after the last), and the operations that they
  depend on (a file is created before it is renamed). Its bounds: at
  most three core operations; two directories of depth two with two
  files each; writes as overwrites at a file's start, middle or end, or
  appends, made to overlap; a new file system of 100 MB.
* **What was run** (paper, 6.1, 6.2, Table 4). 3.37 million workloads a
  file system, in 48 hours on 65 machines with 780 virtual machines,
  all on kernel 4.16: seq-1 (300 workloads), seq-2 (254,000), and seq-3
  in three sets (120,000 of data operations, 1.5 million of metadata
  operations, 1.5 million nested). The operations of seq-1 and seq-2,
  by Table 4: creat, mkdir, fallocate, buffered write, mmap, link,
  direct-I/O write, unlink, rmdir, setxattr, removexattr, remove,
  truncate (13 named, unlink twice, where the text says 14;
  `newBugs.md` has a seq-1 workload with a rename, N10); seq-3's sets
  of metadata and nested operations have rename too. seq-1 and seq-2
  ran on ext4, xfs, F2FS and btrfs, seq-3 on F2FS and btrfs only.
* **Cost** (paper, 6.3 to 6.5). 4.6 s a workload, 84 % of its profiling
  the kernel's delays (up to a second for a mount, two seconds of
  waiting before the unmount); 20 ms to build a crash state and 20 ms to
  check it; about 20 MB of memory.

### 1.4. What it found

* **Known bugs** (paper, 6.2). 24 of the 26 reproduced, on the kernels
  where they were reported.
* **New bugs** (paper, 6.2, Table 5). 10, all reported to and
  acknowledged by the developers: 8 in btrfs, 2 in F2FS, none in ext4
  or xfs. Seven of the btrfs bugs had been in the kernel since 2014.
  Consequences: renames that are not atomic, files and directories
  missing after an fsync, allocated blocks lost, a wrong size. Three
  were found by seq-1 workloads, 300 in all. Patches had been submitted
  for four when the paper was written.
* **Its conclusions** (paper, 1, 6.2, 8). Systematic testing of small
  workloads finds bugs that years of use did not, and variants of bugs
  already fixed: an F2FS bug of `fallocate` with `KEEP_SIZE`, fixed in
  November 2017, was found again with `ZERO_RANGE`.


## 2. Its limits for BergDB

* **Only at persistence points.** B3 neither crashes inside an
  operation nor reorders block requests, and it assumes that the file
  system's journal or copy on write is correct (paper, 4.4). With hard
  sync, BergDB holds no unforced byte at its persistence points
  (section 3.4): every crash state of the method holds the stream
  whole. The tails of 028-77 (a cut record, zeros, other bytes) lie
  between persistence points; 035-04's paper builds such states, this
  one does not.
* **Linux, 2013 to 2018.** ext4, xfs, btrfs and F2FS, kernels 3.12 to
  4.16; the new bugs on 4.16 alone. No APFS or HFS+ (F53), no ZFS, NTFS
  or exFAT. s1 runs Linux 7.0.0-30-generic with ext4 (035-01, section
  5); whether each bug is fixed there was not checked.
* **A power loss or a kernel panic, not a kill.** A crash state is the
  device after the persistence call, and the file system's recovery
  runs at the next mount (paper, 5.1). A kill of the process, as in
  035-01, 035-02 and BergDB's kill tests, leaves the operating system
  and its page cache running, and no recovery of the file system runs.
* **A device that keeps what it was given.** The replay writes every
  recorded request up to the checkpoint. A device that loses flushed
  data, a write that fails and an fsync that fails are not modelled.
* **Small and new.** A new file system of 100 MB and at most three core
  operations; bugs that need many operations or a full file system are
  outside the bounds (paper, 1). BergDB's stream files grow to 200 GB
  (`FileStream.FILE_SIZES`, line 288), and a database's directory sees
  many files made and deleted over its life.
* **Counterexamples, not proofs.** B3 is "sound but incomplete" (paper,
  4.4): a workload outside the bounds is not tested, and a file system
  on which no bug was found is not shown to be correct.
* **Each file system's own guarantee.** A bug is a breach of what the
  file system aims to give, which is more than POSIX asks (paper, 5.1).
  A breach of a guarantee that BergDB does not use, such as ext4's
  persistence of a new file's entry by an fsync of the file alone, is a
  bug in the paper and none for BergDB, which forces the directory too
  (section 3.5).
* **The lists' sources.** The paper shows 16 of the 36 bugs; the others
  are known from the repository's lists, written by the authors, a few
  lines each. Where the paper and the lists differ, both are given
  (section 4.2).


## 3. The findings, and what they mean for BergDB

### 3.1. What an fsync covered is the guarantee that file systems aim to keep

* **The paper** (paper, 2, 3, 4.1, 4.3). The correctness that B3
  checks is that files and directories "which were successfully
  persisted before the crash must survive the crash and not be
  corrupted": their data and their metadata (size, link count, block
  count). Data not explicitly persisted may be lost, and the file
  systems' developers give its loss low priority. Under POSIX an
  `fsync()` need not make data durable; macOS requires `F_FULLFSYNC`
  for that (paper, 2).
* **BergDB (code).** 035-03's candidate (section 2.1), sentence 1:
  every byte before a force that has returned stays as written. With
  hard sync, the default and the Pub API's (`new FileStream(dir)`,
  `DatabaseBuilderImp`, line 390), `FileStream` forces every append
  before it returns (`DbFile.append()`, line 2419), by
  `FileChannel.force(true)` (`FileStreamIo.forceFile()`, line 64):
  `fsync` on Linux, `F_FULLFSYNC` on macOS (011-07). BergDB calls no
  `fdatasync`: there is no `force(false)` and no `FileDescriptor.sync()`
  in its code, and `java/stress/validate-flush-trace.py` refuses an
  `fdatasync` in its trace.
* **What the paper adds.** Sentence 1 is the criterion by which the
  developers of Linux file systems judge their code, and the one that
  this paper tests. The paper says nothing of what a crash leaves of
  data not persisted: "lose" is its word, not "arbitrary", "zeros" or
  "another file's bytes". Sentence 2 of the candidate rests on 035-04's
  paper and on 035-01 and 035-02, not on this one.
* **Status.** Sentence 1 is the file systems' own aim; section 3.2 is
  where they missed it.

### 3.2. It did not always hold: 36 bugs, none in xfs

* **The paper** (paper, Tables 1, 2 and 5; the repository's lists). 26
  bugs reported from 2013 to 2018 and 10 found by the tools, 36 in all;
  38 counted by file system: btrfs 32, F2FS 4, ext4 2, xfs none. Each
  lost or damaged something that had been explicitly persisted, or left
  a file system that cannot be mounted or a directory that cannot be
  removed. Section 4 lists them. The two of ext4 (R22, R23) need
  `fallocate` with `KEEP_SIZE` and `fdatasync`, or a direct-I/O write
  after a buffered one. ACE's seq-1 and seq-2 found no new bug in ext4
  or xfs on kernel 4.16 (paper, 6.2).
* **BergDB (code).** Neither bug of ext4 can hit BergDB: it makes no
  `fallocate`, no `fdatasync` and no direct I/O (section 4.1). On s1's
  file system, ext4, the paper has no bug that BergDB's operations can
  reach.
* **What the paper adds.** Of the 36, 30 need an operation that BergDB
  never makes; 2 can hit it, both in btrfs, neither with a loss of
  stream bytes; 4 are unclear (section 4.6). No bug of the 36 lost the
  forced bytes of a file that was only appended to and forced.
* **Status.** The rule held on ext4 and xfs for every workload of the
  paper. The bugs are of kernels 3.12 to 4.16 (2013 to 2018); whether
  today's kernels, such as s1's 7.0, have any of the six that can hit
  BergDB or are unclear was not checked (section 6).

### 3.3. The bugs are in links, renames, fallocate and overlapping writes

* **The paper** (paper, 3; the repository's lists). Most bugs came from
  a name used again in several operations, or from writes to
  overlapping ranges of a file. Of the 36, 24 involve a hard link or a
  rename; 9 more `fallocate`, a direct-I/O write, `mmap`, an extended
  attribute or a symbolic link; 3 involve only the creation of files
  and directories and fsyncs (R1, R26, N6).
* **BergDB (code).** A stream file changes only by appends at its end,
  one truncation (section 3.7) and its delete as a whole (`FileStream`'s
  Javadoc, "A backup by a copy of the files", lines 80 to 85; section
  4.1). A stream file's name is its first position over 100,000, and a
  new file's position is the stream's length (`newFile()`, line 1774),
  past every file that a cut deleted, as a cut never deletes the last
  file (`pretruncate()`, line 802): BergDB never makes a stream file
  under the name of one it deleted, and `newFile()` refuses a file that
  is there with bytes (line 1783). Names that BergDB uses again:
  `created.txt` and `created.txt.tmp`, with a force of the directory
  after each step (`Util.writeFileDurablyOnce()`, lines 670 to 687;
  `Util.deleteFileDurably()`, line 695). A write over a range written
  before: only the first append after the truncation of a tail of
  zeros, which writes where the zeros were (`DbFile.cutZeroTail()`,
  line 2359; 028-60).
* **What the paper adds.** BergDB's operations lie outside the classes
  where the bugs were found. Its one write over earlier bytes, a
  truncation and then a write, is inside ACE's space (truncate and
  buffered writes are seq-2 operations, and writes were made to
  overlap; paper, 5.2, Table 4), and no bug of the 36 involves a
  truncation.
* **Status.** A property of the present protocol. An option that adds
  operations, such as a new file written with zeros and then
  overwritten (028-78's (c), 028-67's C4), or preallocation, would move
  BergDB towards those classes; listed in section 6.

### 3.4. Crash states only at persistence points: the tail is not tested

* **The paper** (paper, 1, 4.1, 4.4, 5.1). A crash state is the
  recorded block requests replayed in order up to a checkpoint, "the
  state of the storage just after the persistence-related call
  completed". Without a persistence point, "B3 cannot reliably assume
  that the on-storage file-system state has been modified"; inside an
  operation the file system's guarantees are undefined.
* **BergDB (code).** With hard sync its persistence points are each
  append's force (`APPEND`), a new file's force and its directory's
  (`OPEN`, `openForRw()`, lines 1932 and 1933), the truncation's force
  (`ZERO_TAIL`, line 2362), the directory's force after a batch of
  deletes (`runCuts()`, line 924), and `created.txt`'s forces. At each
  of them every byte appended so far is forced, as `append()` returns
  only after its force: a crash state there holds the whole stream, on
  a correct file system. With per-append forcing off (the Core API
  only; `FileStream`'s Javadoc, lines 204 to 220), the unforced tail
  can be on the device in part at a persistence point of another file
  or of the directory, as the file system's write-back happened to
  write it.
* **What the paper adds.** The file systems' developers do not count a
  loss of data that was not persisted as a bug, which is 035-03's
  sentence 2 seen from the file system. The method cannot test BergDB's
  handling of the tail: 028-77's three cases arise between persistence
  points.
* **Status.** Sentence 2 and 028-77's cases need other evidence:
  035-04's paper, 035-01, 035-02, `FileStreamPowerLossTester` (section
  5.3), and a test of a power loss (035's scope).

### 3.5. A new file's name, and the fsync of a directory

* **The paper** (paper, 2, 5.1; the repository's lists). POSIX asks for
  an fsync of a new file and of its parent directory; ext4 persists a
  new file's entry with an fsync of the file, and many Linux file
  systems need no fsync of the parent. Four bugs of btrfs concern
  directories and new files: N6, an entry missing after an fsync of its
  directory; N3, a directory not persisted by its fsync (with a hard
  link); R1, a directory's size counted wrong after one of two new files
  was persisted; R26, the creation of a file fails after a crash.
* **BergDB (code).** For a name it asks what POSIX asks, a force of
  the file and of its directory:
  * a new stream file is made by a `RandomAccessFile` in mode "rw",
    which creates it (`FileStreamIo.open()`, line 22), then forced
    (`OPEN`, line 1932), then its directory forced (line 1933), before
    it takes appends;
  * after a batch of deletes the directory is forced once (`runCuts()`,
    line 924);
  * `created.txt` is written to `created.txt.tmp`, which is forced,
    moved with `ATOMIC_MOVE` and `REPLACE_EXISTING`, and the directory
    forced (`Util.writeFileDurablyOnce()`, lines 670 to 687);
  * `createDirIfNeeded()` forces each directory that it makes and its
    parent (lines 1038 to 1044), and the parent of a directory that is
    there (line 1014);
  * `bergdb.lock` is made by `File.createNewFile()` and its text written
    by a `FileOutputStream`, with no force of its own (`lockDir()`,
    lines 1090 to 1093); the directory is forced later, when the open
    opens or makes a stream file (line 1933); the next open makes the
    lock file again if it is missing (line 1090).
* **What the paper adds.** For a new file's name BergDB does not depend
  on ext4's extra guarantee or another file system's. On btrfs, an
  fsync of a directory did not always persist an entry (N6): N6's lost
  file was never forced itself, while each stream file is forced before
  its directory, so whether N6 can reach a stream file is unclear
  (section 4.4).
* **Status.** Covered by design, with N6 unclear on btrfs. What each
  name costs when lost (code): a stream file, its forced bytes, outside
  the contract (R6 of 010-04); `bergdb.lock`, nothing, it is made again;
  `created.txt`, a start writes it again with the stream's ID
  (`Db.writeCreatedTxtIfMissing()`, line 1968).

### 3.6. Deletes

* **The paper** (paper, Figure 1, Table 4; the repository's lists).
  `unlink` and `remove` are among ACE's operations. Every bug of the 36
  with an unlink in its workload involves a file with more than one
  name: R2, R9, R10 and R24 remove a hard link. In R24 (Figure 1) an
  unlink changes two structures of btrfs that a crash leaves out of
  step, and the file system cannot be mounted.
* **BergDB (code).** A cut deletes whole stream files by `File.delete()`
  (`DbFile.delete()`, line 2150; `FileStreamIo.delete()`, line 90),
  never the last file, oldest first, in a batch after a force of the
  last file up to the cut's length (`forceTo()`, line 951), with one
  force of the directory after the batch (`runCuts()`, line 924). BergDB
  makes no second name for a file: there is no `Files.createLink` in
  its code.
* **What the paper adds.** No bug of a plain unlink of a file with one
  name is among the 36. B3's crash after the directory's fsync has
  every delete of the batch persisted; a power loss that keeps some
  deletes of a batch and not others (028-66) lies between persistence
  points and is not tested.
* **Status.** No counterexample in the paper; 028-66's subsets of a
  batch rest on `FileStreamPowerLossTester` (section 5.3).

### 3.7. Truncation

* **The paper** (paper, Table 4; the repository's lists). `truncate` is
  a seq-2 operation, tested on ext4, xfs, F2FS and btrfs on kernel 4.16.
  No bug of the 36 involves it. The bugs of blocks beyond a file's end
  (R22, N8, N9) need `fallocate` with `KEEP_SIZE`.
* **BergDB (code).** One truncation, which shrinks the last file:
  `DbFile.cutZeroTail()` (line 2359) calls `RandomAccessFile.setLength()`
  (`FileStreamIo.truncate()`, line 87) with the stream's part of the
  file, then forces it (`ZERO_TAIL`), at the first append after an open
  that left a tail of zeros out (line 2386), or at a cut that deletes
  files before it (`pretruncate()`, line 815). No other `setLength()`
  and no `fallocate` outside test code.
* **Status.** No counterexample in the paper.

### 3.8. Bugs stay hidden for years and come back as variants

* **The paper** (paper, 3, 6.2). A bug of hard links was in btrfs from
  2008 to 2015 and came back through another code path four months
  after its fix; seven of the new btrfs bugs had been in the kernel
  since 2014 and were found in two days; three were found among 300
  seq-1 workloads; an F2FS bug of `fallocate` came back with another
  flag. Such bugs are "hard to find manually" (paper, 6.2).
* **BergDB (code and items).** Its crash tests run kills on F53 (APFS)
  and s1 (ext4) (`java/stress/kill-restart.sh`; 035-01, 035-02), and a
  model of the file system at the `FileStreamIo` boundary
  (`FileStreamPowerLossTester`); none runs a file system's recovery on
  the block requests of BergDB's own workload (section 5.3).
* **What the paper adds.** A bug of a file system that BergDB's own
  workload reaches is found by running that workload, with the file
  system's recovery after each crash state. The paper ran no workload
  of BergDB's length: many appends and forces to files of up to 200 GB,
  and files made and deleted over a database's life.
* **Status.** Open (section 6).


## 4. The paper's bugs against BergDB's file operations

### 4.1. BergDB's file operations, read in the code

Read on `main` at `203ba91d`: for each operation, whether BergDB makes
it, and where.

* **Appends: yes.** `DbFile.append()` (line 2375) checks the file's
  length, seeks to its end, and writes at most `WRITE_MAX`, 5 MB, a
  `write()` (`FileStreamIo.write()`, `RandomAccessFile.write`, line 27);
  buffered I/O, through the page cache. With hard sync it then forces.
* **Forces: yes.** `FileChannel.force(true)` on a file's handle
  (`FileStreamIo.forceFile()`, line 64) and on a channel of a directory
  opened for reading (`FileStreamIo.forceDirectory()`, line 77;
  `Util.forceDirectory()`, line 719). No `fdatasync`, no `sync()`, no
  `msync`.
* **A new file in the database's directory, and a force of the
  directory: yes.** `openForRw()` (line 1912), from `newFile()` (line
  1762) and, for the first file, from the first append (line 599).
* **Deletes of old files: yes.** Whole files, never the last, by
  `File.delete()`, in batches with one force of the directory
  (`runCuts()`, line 894). Also `deleteAllFiles()` (line 1718), from
  `seekFirstPos()`, which is package-private and used by `FileStream`'s
  own tests (line 3179).
* **A truncation at a start: yes, one.** `cutZeroTail()`, shrinking only
  (section 3.7).
* **`created.txt`: yes.** Deleted with a force of the directory before
  a creation's first byte (`Db`, line 2297); written by a rename of a
  forced `created.txt.tmp` and a force of the directory, at the creation
  (`Db`, line 1607) and at a start whose `created.txt` names no ID
  (`Db`, line 1564).
* **No renames of stream files: confirmed.** `DbFile.delete()` renames
  a file only if `renameAsDelete` is set (line 2157); the field is
  private, `false` (line 373) and set nowhere; `FileStreamIo.rename()`
  is called only there. The one rename is `created.txt`'s, within the
  database's directory.
* **No overwrites: confirmed, but one case.** Every append writes at
  the file's length (line 2409); the one write over earlier bytes is
  the first append after a zero tail's truncation (section 3.3).
* **No hard links, no `fallocate`: confirmed.** Nor symbolic links,
  direct I/O, `mmap` or extended attributes: no `Files.createLink`,
  `createSymbolicLink`, `ExtendedOpenOption`, `MappedByteBuffer`,
  `FileChannel.map`, `UserDefinedFileAttributeView` or preallocation in
  `java/src` outside test code (searched 2026-11-30; a `map()` and
  `transferTo()` in `FileStream.java`, from line 4053, are a test's
  wrapper channel).
* **Also:** `bergdb.lock`, made once, never forced, never deleted,
  locked by `FileChannel.tryLock()` on one byte at 2^62 (lines 328 and
  1111); the database's directory, made by `mkdirs()` with forces
  (section 3.5); reads by positional reads on a read channel of each
  file (`DbFile.read()`, line 2181).
* **The system calls.** On Linux, `java/stress/flush-order.sh` traces
  `openat`, `write`, `fsync`, `fdatasync`, `unlink` and `unlinkat` of
  `FlushOrderProbe` with strace (011-07, 2026-10-14). The truncation
  (028-60, 2026-11-26) and `created.txt`'s rename (028-88, 2026-11-28)
  came after that audit, and its filter does not trace `ftruncate`,
  `rename` or `mkdir`.

### 4.2. How the bugs are listed and sorted

* **Numbers.** R1 to R26 are the 26 known bugs in the order of the
  repository's `reproducedBugs.md`, named as there (most by their
  xfstests test); N1 to N10 are the new bugs in the order of the paper's
  Table 5, which is the order of `newBugs.md`. The paper's Table 2
  shows five of the R bugs: its bugs 1, 2, 4 and 5 are R1, R4, R18 and
  R23 by their workloads and references, its bug 3 is R2 by its
  workload and the paper's reference 30; its Figure 1 is R24.
* **Kernels.** The kernel of each R bug is the one that the repository
  names. Table 1 gives the kernel where a bug was reported, or, if the
  report named none, the latest where B3 reproduced it (paper, 3); the
  repository's counts differ from Table 1's for 4.4 (8 against 9), 4.15
  (2 against 3) and 4.16 (3 against 1). The paper says that 24 of the 26
  were reproduced (paper, 6.2); the repository's list says 26. The N
  bugs are of kernel 4.16 (`newBugs.md`), with the year from which each
  was present (paper, Table 5).
* **Classes**, by the workload as the paper or the list describes it:
  * **can hit**: BergDB makes the workload's operations, on files of the
    same kind, in the same order, with the same persistence point;
  * **cannot**: the workload needs an operation that BergDB never makes
    (section 4.1);
  * **unclear**: BergDB makes the operations, but in another order or
    with another persistence point, and the paper does not say whether
    that avoids the bug.
  "Cannot" is about the workload described; the paper's own finding is
  that a bug can be reached through another code path (paper, 3).

### 4.3. Can hit BergDB (2)

* **R1. generic_034** (btrfs, 3.13; paper, Table 2, bug 1). Two files
  created in a directory and one of them persisted; at the log's replay
  the directory's size is counted wrong, and the directory cannot be
  removed after its files are deleted. Patched in September 2014
  (paper, reference 27). **BergDB (code):** it makes `bergdb.lock`
  (never forced) and stream files (each forced, and the directory) in
  one directory. If hit: the database's directory cannot be removed
  after its files are; no stream byte is lost.
* **R26. btrfs_inode_eexist** (btrfs, 4.16). A file created and
  persisted by an fsync; after the crash and the log's replay, the
  creation of a new file fails with `EEXIST`, as the highest inode
  number in use is not computed again after the replay. **BergDB
  (code):** it makes and forces stream files; after a crash, its next
  new file (`newFile()`) would fail to open, `openForRw()` keeps the
  `IOException` as the stream's failure (lines 1958 to 1960), and the
  database's appends fail; a start that writes `created.txt` again
  would fail the same way. If hit: no byte lost; the database cannot
  append after the crash.

### 4.4. Unclear (4)

* **R13. generic_322** (btrfs, 3.12). A file written, renamed within
  its directory, and the renamed file fsynced: after the crash the
  rename is lost. **BergDB (code):** its one rename, `created.txt.tmp`
  to `created.txt` in the database's directory, comes after a force of
  the file and is followed by a force of the directory; BergDB never
  forces the file under its new name. If hit: `created.txt` missing,
  which a start writes again.
* **R18. generic_342** (F2FS, 4.15, paper, Table 2, bug 4:
  `pwrite(x)`, `rename(x,y)`, `pwrite(x)`; btrfs, 4.4). A file renamed,
  a new file made under the old name and fsynced: the renamed file is
  lost. **BergDB (code):** it makes `created.txt.tmp` again only at a
  later write of `created.txt` (a creation, or a start whose
  `created.txt` names no ID), after the force of the directory that
  followed the rename. If hit: `created.txt` lost, written again at the
  next start.
* **R21. generic_376** (btrfs, 4.4). A file renamed within its
  directory, a new file made under the old name, and the renamed file
  fsynced: the new file is lost. **BergDB (code):** it never forces
  `created.txt` by its own name, and makes the old name again only as
  in R18. If hit: `created.txt.tmp` lost, which the next write of
  `created.txt` makes again (`Util.writeFileDurably()`'s Javadoc).
* **N6.** "Fsync of directory not persisting its files" (btrfs, 4.16,
  present since 2014; paper, Table 5, bug 6, "Directory entry missing
  after fsync on directory"): `mkdir test`, `mkdir test/A`,
  `touch test/foo`, `touch test/A/foo`, `fsync test/A/foo`,
  `fsync test`; after the crash `test/foo` is missing. **BergDB
  (code):** it makes files in its directory and forces the directory,
  but makes no subdirectory there, and forces each stream file itself
  before the directory; `bergdb.lock` is made and never forced itself,
  as `test/foo` was. Whether the subdirectory or the unforced file is
  needed for the bug is not said. If hit on a stream file: a new file's
  name lost after its directory was forced, and with it forced bytes;
  on `bergdb.lock`: nothing, the next open makes it again.

### 4.5. Cannot hit BergDB (30), by the operation BergDB never makes

**A hard link (11).** BergDB never makes one.

* **R2. generic_039** (btrfs, 3.13; paper, Table 2, bug 3:
  `link(x,A/x)`, `link(x,A/y)`, `unlink(A/y)`). A link count
  decremented and fsynced: the directory's size is wrong, and the
  directory cannot be removed.
* **R3. generic_041** (btrfs, 3.13). An inode with many hard links, one
  turned into an extended reference, fsynced: the log's replay fails
  and the file system cannot be mounted.
* **R4. generic_056** (btrfs, 3.13; paper, Table 2, bug 2: `pwrite(x)`,
  `link(x,y)`). A file written and fsynced, then a hard link made and
  the log persisted: the file's data lost (its size replayed wrong).
* **R7. generic_090** (btrfs, 3.12). Data appended to a file and
  fsynced, after a hard link to the file made in an earlier
  transaction: the appended data lost, as the fsync did not log the new
  size. The only bug of the 36 that lost appended, fsynced data; its
  condition is the hard link.
* **R8. generic_104** (btrfs, 4.1.1). Hard links to two files in one
  directory, one of them fsynced: the directory cannot be removed.
* **R9. generic_106** (btrfs, 3.13). A hard link removed, the inode
  evicted, fsynced: the directory cannot be removed.
* **R10. generic_107** (btrfs, 3.13). As R9, the link in another parent
  directory.
* **R24. btrfs_link_unlink** (btrfs, 4.16; paper, Figure 1). `create
  foo`, `link foo bar`, `sync`, `unlink bar`, `create bar`,
  `fsync bar`: the log cannot be replayed, and the file system cannot
  be mounted.
* **N3.** Directory not persisted by fsync (btrfs, 4.16, since 2014;
  patched): `link B/foo A/C/foo`, `fsync A`; `A` and its contents
  missing.
* **N5.** Hard links not persisted by fsync (btrfs, 4.16, since 2014):
  `link A/foo B/foo`, `fsync A/foo`, `fsync B/foo`; `B/foo` and `B`
  missing.
* **N7.** Fsync of a file does not persist all its names (btrfs, 4.16,
  since 2014): `link foo A/bar`, `fsync foo`; `A/bar` missing.

**A rename of a directory, or of a file to another directory (9).**
BergDB's one rename is of a file within its directory.

* **R12. generic_321** (btrfs, 3.12). A file moved to another
  directory, the directory and the file fsynced: the file in both
  directories, and it cannot be removed from the destination.
* **R15. generic_335** (btrfs, 3.13). A file moved to another
  directory, the old directory's parent fsynced: the file lost.
* **R16. generic_336** (btrfs, 4.4). A file moved to another directory
  and fsynced, its old directory logged before: the file lost.
* **R17. generic_341** (btrfs, 4.4). A directory renamed, a new one
  made under its old name and fsynced: the renamed directory and all
  its files lost.
* **R19. generic_343** (btrfs, 4.4). A directory moved to a new parent,
  the new parent logged: the directory in both parents.
* **N1.** Rename atomicity broken, the file disappears (btrfs, 4.16,
  since 2014): `A/bar` persisted, `rename B/bar A/bar`, a sibling
  `A/foo` and `A` fsynced; both `A/bar` and `B/bar` lost.
* **N2.** Rename atomicity broken, the file in both places (btrfs,
  4.16, since 2018): renames of directories and of a file between them.
* **N4.** Rename not persisted by fsync (btrfs, 4.16, since 2014):
  `rename A B`, a file in `B` and `B` fsynced; `B` and its contents
  missing.
* **N10.** A persisted file disappears (F2FS, 4.16, since 2016;
  patched): `rename A B`, `touch B/foo`, `fsync B/foo`; after the crash
  `B/foo` is not there, the file persisted in another directory.

**A symbolic link or a special file (2).**

* **R20. generic_348** (btrfs, 4.4). A symbolic link made and its parent
  fsynced: the link empty after the crash.
* **R25. btrfs_rename_special_file** (btrfs, 4.16). A FIFO, a device
  file or a symbolic link renamed, and a hard link made under its old
  name: the file system cannot be mounted.

**`fallocate` (5).**

* **R5. generic_059** (btrfs, 3.13). A hole punched in part of a page
  and fsynced: the fsync was a no-op, the data wrong.
* **R11. generic_177** (btrfs with no-holes, 4.1.1). Holes punched in
  overlapping ranges and fsynced: the extents wrong.
* **R22. generic_468** (ext4 and F2FS, 4.4). `fallocate` with
  `KEEP_SIZE`, then `fdatasync`: the blocks beyond the end lost.
* **N8.** Allocated blocks lost after fsync (btrfs, 4.16, since 2014;
  patched): `fallocate -k` beyond the end, `fsync`.
* **N9.** A file recovers to a wrong size (F2FS, 4.16, since 2015;
  patched): `fallocate` with `ZERO_RANGE` and `KEEP_SIZE` beyond the
  end, then an fsync (`newBugs.md` says `fdatasync`): the size wrong.

**A direct-I/O write (1).**

* **R23. generic_ext4_direct_write** (ext4, 4.15; paper, Table 2, bug
  5). A buffered write that extends a file, then a direct write: the
  size 0 with blocks allocated, the data lost.

**`mmap` (1).**

* **R14. generic_325** (btrfs, 3.16). An `msync` of a range covering a
  part of the dirty pages, then of the rest: the second a no-op, the
  data wrong.

**An extended attribute (1).**

* **R6. generic_066** (btrfs, 3.13). An extended attribute removed and
  the file fsynced: the attribute back after the replay.

### 4.6. The counts

* **Can hit: 2**, R1 and R26, both in btrfs; neither loses stream bytes:
  a directory that cannot be removed, a file that cannot be created
  after a crash.
* **Unclear: 4**, R13, R18 and R21 of `created.txt`'s rename (btrfs; R18
  also F2FS), whose loss a start repairs, and N6 of a directory's fsync
  (btrfs).
* **Cannot: 30**: a hard link 11, a rename of a directory or to another
  directory 9, a symbolic link or a special file 2, `fallocate` 5, a
  direct-I/O write 1, `mmap` 1, an extended attribute 1.
* **By file system**, the six that can hit BergDB or are unclear: all
  in btrfs, R18 in F2FS too; none in ext4 or xfs.


## 5. The method, and what running it on BergDB would take

A note of facts, not a plan.

### 5.1. What CrashMonkey can and cannot find

* **Can.** A file system's failure to keep, after its own recovery,
  what a completed `fsync`, `fdatasync` or `sync` covered: data, size,
  link count, block count of each persisted file and directory, and
  whether they can still be changed (paper, 5.1). Black box: no change
  of the file system; ported to a new kernel by its two modules only
  (paper, 5.1).
* **Cannot, in the paper's mode.** A crash inside an operation or
  between persistence points; a reordering of block requests; a bug of
  the journal or of copy on write itself; a device that drops flushed
  data; an fsync that fails (paper, 4.4). The repository's
  documentation (`docs/workload.md`, `docs/CrashMonkey.md`) describes a
  second mode, without the flag `-P`: the recorded requests permuted
  within the barriers, 10,000 crash states by default, with checks that
  the user writes; the automatic checker needs `-P`, the in-order mode.
  The paper does not use or evaluate the permuted mode.
* **What it needs of a workload** (paper, 5.1; `docs/workload.md`). A C++
  test with `setup()`, `run()` and `check_test()`; in `run()`, the calls
  of `open`, `close`, `rename`, `fsync`, `fdatasync`, `sync` and `msync`
  through CrashMonkey's wrappers (`cm_->CmOpen` and so on), and a
  checkpoint (`cm_->CmCheckpoint()`) after each persistence operation.
  A background mode runs a workload outside the harness, between
  `begin_log` and `end_log`, with a tool `cm_checkpoint` among the
  repository's user tools; whether the automatic checker works in that
  mode, the documentation does not say.

### 5.2. The tools today (checked 2026-11-30)

* **CrashMonkey and ACE**, <https://github.com/utsaslab/crashmonkey>
  (Apache 2.0): not archived; the last commit 2022-10-01 (its README);
  the last change of code 2021-09-10 (a fix of a serialization); a port
  to Linux 5.6 in April 2020. Its README names the kernels it was
  tested on: 3.12, 3.13, 3.16, 4.1, 4.4, 4.15, 4.16, 5.5 and 5.6; its
  setup recommends Ubuntu 16.04 in a virtual machine, with the kernel's
  headers and the tools of the file systems (`btrfs-tools`,
  `f2fs-tools`, `xfsprogs`). 26 issues open, the newest opened on
  2024-11-30. No kernel after 5.6 is named; whether its modules build
  on a kernel of 2026 was not tried.
* **dm-log-writes**, the device-mapper target that the paper compares
  with (paper, 7, reference 4): in the mainline kernel since 2015 (the
  commit `0e9cebe72459`, "dm: add log writes target", committed on
  2015-04-15), `CONFIG_DM_LOG_WRITES`, a module `dm-log-writes`; its
  source was last changed on 2026-02-22, a fix of it on 2025-12-10. By
  the kernel's documentation
  (`Documentation/admin-guide/device-mapper/log-writes.rst`, read
  2026-11-30): it passes the I/O to one device and logs every write to
  a second, in the order of completion; a write is logged at the next
  flush request, and only if it had completed when that flush was
  issued, "to simulate the worst case scenario with regard to power
  failures"; a user puts marks in the log (`dmsetup message ... mark
  NAME`); a tool, `replay-log`
  (<https://github.com/josefbacik/log-writes>, last pushed 2024-07-09),
  replays the log onto a device up to a mark, or from a mark on with a
  check, such as `fsck`, at each FUA request. xfstests has helpers for
  it (`common/dmlogwrites`, which needs `LOGWRITES_DEV` and
  `log-writes/replay-log`). Unlike CrashMonkey it has no checker: the
  user brings one (paper, 7).
* **Neither runs on macOS.** Both are Linux block-layer tools; APFS and
  HFS+ (F53) are out of their reach.

### 5.3. What BergDB has today

From the code and the scripts on `main` at `203ba91d`; 035-04, section
4, describes the same tools.

* **`java/stress/flush-order.sh`** (011-07; functional, run by hand: it
  is in none of `before-commit.sh`, `night.sh`, `week.sh`, `timing.sh`
  or the level scripts). `FlushOrderProbe` writes 650,000 bytes to a
  new `FileStream` in a new directory two deep, cuts at 400,000,
  closes, opens again and reads the bytes back. On macOS the calls are
  traced by an interposed library, on Linux by strace;
  `validate-flush-trace.py` checks that every write to a stream file is
  followed by a successful `F_FULLFSYNC` (macOS) or `fsync` (Linux) of
  it, that there is no `fdatasync` and on macOS no plain `fsync`, that
  each unlink comes in the order of the files' names and after the
  surviving files and their directory were forced, and that the
  directory is forced after the last unlink. It checks the order of the
  calls, not what a device keeps.
* **`FileStreamPowerLossTester`** (its `@Nano` tests; `PowerLossTest`
  in `java/stress/level3.sh`). A model of the file system at the
  `FileStreamIo` boundary, which `FileStream`'s constructor takes for
  tests ("Tests replace the physical operations through it while
  exercising the production code", `FileStreamIo`'s Javadoc): written,
  forced and durable names kept apart; images at each event with the
  forced bytes, a prefix of the unforced tail, holes with forcing off,
  and any subset of a batch's deletes; each image started by a new
  database. Of the methods here it is the nearest to CrashMonkey's
  oracle and crash states, for BergDB's own trace, under a model of the
  file system, not a real one.
* **Kills.** `java/stress/kill-restart.sh` (`KillRestartHarness`, the
  Pub layer; 1,000 kills in `night.sh`, more in `week.sh`): a child JVM
  killed with SIGKILL at random and started again, each start checked
  against a journal (a prefix with every synced transaction). 035-01's
  and 035-02's probes: kills on F53 and s1. A kill tests neither a power
  loss nor a file system's recovery.

### 5.4. What a run of BergDB's workload would take

The facts that bear on it, from sections 5.1 to 5.3:

* **A Linux machine where kernel modules can be loaded**: root, to load
  modules (CrashMonkey's two, or `dm-log-writes`), to make block
  devices and to mount; CrashMonkey's documentation recommends a
  virtual machine, as a bug in its modules can bring the system down.
  s1 is a virtual private server (035-01, section 5); whether its
  kernel, 7.0.0-30-generic, has the `dm-log-writes` module was not
  checked.
* **A file system per run**: ext4 (s1's), and xfs, btrfs or F2FS as
  035's scope decides; CrashMonkey's documentation says btrfs and F2FS
  need at least 100 MB.
* **The persistence points of BergDB's workload**: a JVM's calls do not
  go through CrashMonkey's C++ wrappers. `FileStreamIo` is where every
  write, force, creation, delete and truncation of a stream file, and
  every force of the directory, passes (code: `write()`, `forceFile()`,
  `forceDirectory()`, `open()`, `delete()`, `truncate()`, all
  overridable; `bergdb.lock`, `mkdirs()` and `created.txt` do not pass
  there), so a mark after each force could be given from there, to
  `cm_checkpoint` or to `dmsetup message ... mark`.
* **A checker**: CrashMonkey's AutoChecker compares files with an
  oracle; for BergDB the check is a start of the database on each crash
  state, compared with the transactions whose sync returned before the
  mark, as `FileStreamPowerLossTester` and `KillRestartHarness` do.
* **What it would show**: whether a real file system's recovery keeps
  BergDB's forced bytes and durable names at each persistence point
  (sentence 1 of 035-03's candidate, section 3.1). Not the tail after
  the last force (section 3.4), unless the replay stops between marks,
  which `replay-log` can do by FUA requests and CrashMonkey by its
  permuted mode.
* **Not on F53**: APFS would need another way, such as a virtual
  machine stopped hard (035's scope).


## 6. Open questions for 035-03

Each is a question that the paper does not settle for BergDB.

1. **Which file systems does the contract name?** Sentence 1 rests on
   the file system's correctness; the paper found no bug in ext4 or xfs
   that BergDB's operations reach, and two in btrfs (R1, R26), with four
   unclear (section 4.6). Does 035-03 name file systems on which BergDB
   is supported or tested, and is a file system's bug that loses forced
   bytes outside the contract, as R6 of 010-04 says of damage today?
2. **Today's kernels.** The bugs are of kernels 3.12 to 4.16 (2013 to
   2018); s1 runs 7.0. Are the six that can hit BergDB or are unclear
   fixed there, by the kernel's history or by a run?
3. **A stream file that cannot be created after a crash (R26).**
   `newFile()` fails, and the stream with it. Is that a case of the
   fault model, with who handles it?
4. **The names that BergDB needs durable.** A stream file's name
   (forced file and directory), the deletes of a batch, `created.txt`'s
   rename, `bergdb.lock` (never forced). Does 035-03 state each, with
   what its loss costs (section 3.5), and N6 on btrfs?
5. **The operations as part of the model.** BergDB's protocol stays out
   of the classes where the bugs were (hard links, renames, `fallocate`,
   direct I/O, `mmap`, overlapping writes; section 3.3). Does 035-03
   state the operations that `FileStream` uses, so that an option that
   adds one (028-78's (c), 028-67's C4: a new file written with zeros
   and then overwritten; preallocation) is weighed against them?
6. **Evidence for sentence 2.** This paper tests only persistence
   points (section 3.4). Which evidence does 035-03 take for the tail:
   035-04's paper, 035-01, 035-02, `FileStreamPowerLossTester`, a test
   of a power loss?
7. **A block-level test of BergDB's own workload.** CrashMonkey (no
   commit since 2022-10-01, kernels to 5.6) or `dm-log-writes` (in the
   mainline kernel, used by xfstests), on a Linux virtual machine: is
   it part of 035's work on a power loss (035-03, section 2.4, step 3),
   on which file systems, and with marks at persistence points only, or
   between them too (section 5.4)?
8. **The audit of the system calls.** `flush-order.sh` does not trace
   the truncation of 028-60 or `created.txt`'s rename of 028-88, which
   came after it, and no gate runs it (section 4.1; 035-04, section 5,
   question 8). Is it to cover them?


## Log

2026-11-30. Created at Frans's request (035-03, a reading of the same
kind as 035-04, in release 2026.7). The paper read in full, and the
tools' repository's lists of bugs; the code read on `main` at
`203ba91d`, not run. Sections 1 to 6: the paper in brief, its limits,
eight findings with BergDB's evidence and status, the 36 bugs against
BergDB's file operations (2 can hit BergDB, 4 unclear, 30 cannot), the
method and what running it on BergDB would take, and eight open
questions.
