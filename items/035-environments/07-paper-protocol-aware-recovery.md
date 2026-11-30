# 035-07. A reading of Alagappan et al., FAST 2018: a crash's torn tail told from damage

Created 2026-11-30 by Frans Lundberg. Status: open.

A reading of one paper for 035-03, at Frans's direction (2026-11-30):
what the paper finds of storage faults and of a log's recovery from
them, and for each finding what it means for BergDB's code and
assumptions as they are on `main` at `203ba91d`, with the evidence. It
follows 035-04, the first reading; Frans asked for more readings of its
kind on 2026-11-30, and 035-03, section 2.8, named this paper for
telling a cut tail from damage. BergDB is a database of one node, not a
replicated one, so most of the paper's protocol does not apply
(section 2); what applies is its model of storage faults, how the
systems it studies react to a faulty log entry, and how a log can tell
a crash's torn tail from damage of an entry that was once durable. This
is not a decision: it recommends no option of 028-77 or 028-78 and
proposes no storage model. Where the paper does not settle a question
for BergDB, the question is listed in section 5. Frans decided on
2026-11-12 that detecting damaged bytes that are not a torn tail is a
best effort, of low priority, as the storage owns the integrity of the
bytes (R6 of 010-04; 024-28, section 7); where the paper bears on that
line between a torn tail and damage, it is recorded here, not argued.

The paper: Ramnatthan Alagappan, Aishwarya Ganesan, Eric Lee, Aws
Albarghouthi, Vijay Chidambaram, Andrea C. Arpaci-Dusseau, Remzi H.
Arpaci-Dusseau, "Protocol-Aware Recovery for Consensus-Based Storage",
16th USENIX Conference on File and Storage Technologies (FAST '18),
2018, pages 15 to 31;
<https://www.usenix.org/system/files/conference/fast18/fast18-alagappan.pdf>.
Read in full on 2026-11-30 in that version, the open-access PDF of the
conference's proceedings; its PDF is not kept in the repository. Its
sections, tables and figures are cited as "paper, 3.3.3", "paper, Table
2" and "paper, Figure 3". The proof of its claim on the last entry of a
log (paper, 3.3.3, a footnote; its reference [1]) is published apart
and was not read.

Each statement on BergDB's code below was read in the code at
`203ba91d`, not run, with the file and method named; a statement taken
from an item cites the item. The paper's terms used below: an RSM, a
replicated state machine, a system of several nodes that apply the same
log of commands (ZooKeeper and LogCabin are the two studied in depth);
an entry, a record of that log; CTRL, the paper's corruption-tolerant
replication; CLSTORE, its local storage layer; a persist record, the
small record that says an entry was written (paper, 3.3.3).


## 1. The paper in brief

### 1.1. What it asks

* **One question** (paper, 1): how a system that keeps a replicated log
  should recover from storage faults, data on one node that is
  corrupted or cannot be read, from the copies on the other nodes,
  without losing committed data and while staying available.
* **Its answer, protocol-aware recovery** (paper, 1, 3): recovery that
  uses what the protocol knows (which node leads, which entries are
  committed), as against recovery that acts on the faulty node alone.

### 1.2. The storage fault model

* **Two kinds of fault in data** (paper, 2.1): block errors, or latent
  sector errors, where the device finds a problem with a block and
  returns an error when it is read; and corruption, from lost and
  misdirected writes that the device does not detect. Causes named:
  media errors, program and read disturbance, and bugs in firmware,
  device drivers and file systems.
* **How often** (paper, 2.1): such faults are "rare compared to
  whole-machine failures", but "in large-scale distributed systems,
  even rare failures become prevalent"; studies of flash and of hard
  drives show block errors to be common, and studies and anecdotes the
  prevalence of corruption. The paper gives no figure of its own; it
  cites Bairavasundaram et al. (latent sector errors, SIGMETRICS 2007;
  corruption, FAST 2008), Schroeder et al. (FAST 2010, FAST 2016) and
  others.
* **What the file system makes of them** (paper, 2.1, 3.1): many file
  systems pass the fault on: "ext4 silently returns corrupted data if
  the underlying device block is corrupted"; btrfs returns an error;
  ZFS may mask most outcomes.
* **The model** (paper, 3.1, Table 2): nodes crash and recover, the
  network fails, and besides, persistent data on a node can be
  corrupted or inaccessible: several contiguous blocks, or a few bits
  or bytes of one block. Faults in the file system's metadata are
  included, each with its outcome and causes:
  * files or directories missing (a directory entry corrupted, or a
    faulty inode removed by fsck);
  * files or directories that cannot be opened (an inode's sanity
    check fails, permission bits corrupted);
  * a file "with more or fewer bytes" (the size field of its inode
    corrupted);
  * a file system mounted read-only (its journal corrupted, fsck not
    run), or not mountable (its superblock corrupted).
  The paper verified by fault injection that these outcomes occur on
  ext4.

### 1.3. How it measures

* **The systems** (paper, 2.3, 4): ZooKeeper (3.4.8) and LogCabin (1.0)
  in depth; etcd and a Paxos-based prototype (epaxos) in the taxonomy;
  and approaches of published and proprietary systems (Bolosky et al.,
  NSDI 2011; Chandra et al., "Paxos Made Live", 2007).
* **Fault injection** (paper, 5.1): targeted corruptions of chosen
  entries, random corruptions and errors of a file-system block of the
  log, crashes at chosen points that leave nodes lagging, and faults in
  the file system's metadata; reads by clients then show whether the
  cluster is correct, unsafe (data lost or wrong) or unavailable. A
  cluster of three nodes, Linux 3.13, ext4 on SSD and HDD (paper, 5).
* **Model checking** (paper, 5.1.1): a model of CTRL's log recovery in
  Python, more than 2.5 million log states; and CTRL's recovery added
  to the TLA+ specification of Raft.

### 1.4. What it found

* **A taxonomy of reactions** (paper, 2.3, Table 1). Oblivious of the
  protocol: NoDetection (no checksums: some Paxos prototypes, and
  LogCabin's snapshots), Crash (stop the node at a fault), Truncate
  (discard the faulty entry and every entry after it, and go on),
  DeleteRebuild (delete the node's data by hand and restart it). Aware
  of the protocol: MarkNonVoting (Chandra et al.), Reconfigure, and
  Byzantine fault tolerance. Each is unsafe or unavailable in some
  scenario of the paper's Figure 1.
* **Crash** (paper, 2.3): LogCabin, ZooKeeper and etcd crash sometimes
  when their logs are faulty, ZooKeeper when a snapshot is. A storage
  fault persists: "the node will encounter the same fault and crash
  again until manual intervention, which is error-prone and may cause
  a data loss."
* **Truncate** (paper, 2.3, Figure 2): found in ZooKeeper and LogCabin.
  A node that truncates its log at a corrupted entry loses committed
  entries locally; with lagging nodes it can then form a majority, and
  the loss becomes the cluster's, with no error. ZooKeeper truncates
  when the tail of a transaction is corrupted and crashes when its
  header is (paper, 5.1.1).
* **The cause** (paper, 3.3.3): "Most log-based systems conflate these
  two cases", an entry partly written at a crash and an entry durable
  and corrupted later: "they treat a mismatch as a crash", and discard
  the entry and all entries after it.
* **The counts** (paper, 5.1, Tables 4 and 5):
  * targeted corruptions of four entries on three nodes, 4,096
    combinations: recovery is possible in 2,401 (a correct copy of each
    entry exists on some node); the original systems recover in 46 of
    them, where no node or one node is corrupted, and are unsafe
    (truncate) or unavailable (crash) in the other 2,355 (Table 4(a));
  * a random block of the log corrupted, 5,000 cases: the original
    LogCabin unsafe or unavailable in about 30 % ((738 + 793)/5000),
    ZooKeeper in about 30 %; a random block error: both crash the
    node, unavailable in about 50 % (Table 4(b));
  * faults in the file system's metadata, 1,000 cases a system: the
    original systems at times crash, on a failed deserialization or an
    assertion, and at times do not detect the fault and go on, unsafe in
    36 cases (LogCabin) and 192 (ZooKeeper) (Table 5(b)).

### 1.5. CTRL, the paper's answer

* **The local layer, CLSTORE** (paper, 3.3, 4.1):
  * detection: a checksum (CRC32) of each log entry, of each 4 KB chunk
    of a snapshot and of the metainfo (in LogCabin the current term and
    the vote, in ZooKeeper the accepted and the current epoch); an
    I/O error (EIO) is caught, and the item's buffer filled with zeros,
    so that it fails its checksum and is handled as a corruption;
  * the log: preallocated files of a fixed size, the head of each
    reserved for its entries' identifiers, ⟨index, epoch, offset,
    checksum⟩, 32 bytes each, at least a few megabytes from the
    entries; an entry and its identifier are written with `pwrite` and
    forced by one `fsync` (paper, Figure 3(b)); the identifier is also
    the entry's persist record;
  * the metainfo in two checksummed copies; snapshots and metainfo are
    written to a temporary file and renamed;
  * a fault in the file system's metadata, or an entry and its
    identifier both faulty: the node crashes.
* **Crash-corruption disentanglement** (paper, 3.3.3): section 3.5
  below.
* **The distributed layer** (paper, 3.4, 3.5): the leader repairs the
  followers; to repair its own log it asks the followers, and discards
  a faulty entry, with every entry after it, only when a majority says
  that it does not have the entry, so that the entry was never
  committed; it waits while that is not known. Snapshots are taken at
  the same index on every node, at a marker in the log, so that a
  faulty chunk is repaired from another node's copy.
* **The guarantee** (paper, 3.2): committed data is never lost while one
  correct copy exists; when none exists, the system stays unavailable.
* **Results** (paper, 5): correct in every injected case; an overhead of
  8 to 10 % on HDD with 32 clients, at most 4 % on SSD; one faulty entry
  repaired in 1.2 ms (7 KB sent), where the original LogCabin took 1.24 s
  (32 MB); about 1,500 lines of code in each system.


## 2. Its limits for BergDB

* **A replicated system.** CTRL repairs one node from the copies on the
  others (paper, 3.4, 3.5). BergDB runs on one node with no replica:
  replication is a requirement of the storage model, not implemented
  (035-03, section 1). The distributed protocol does not apply, and the
  paper says itself that once a crash and a corruption are told apart,
  "there is little a single-machine system can do to recover the
  corrupted data" (paper, 3.3.3). What applies: the fault model (paper,
  2.1, 3.1), the local reactions of the systems studied (paper, 2.3,
  5.1) and the local layer, CLSTORE (paper, 3.3, 4.1).
* **Fault injection, not field data.** The paper measures how systems
  react to faults that it injects, not how often faults occur; its words
  on frequency cite other studies (section 1.2).
* **Linux, ext4, 2018.** The evaluation runs Linux 3.13 on ext4, and the
  outcomes of metadata faults are verified on ext4 only. Nothing on
  APFS (F53) or on other systems; the systems' behaviour is that of
  the versions studied, ZooKeeper 3.4.8 and LogCabin 1.0.
* **A crash is any crash.** The paper does not separate a kill of the
  process from a power loss. Its disentanglement assumes that a crash
  leaves arbitrary state only in what was written after the last
  `fsync` that returned, with the writes between two `fsync`s reordered
  (paper, 3.3.3, citing among others Pillai et al., read in 035-04). A
  kill on APFS left its wrong bytes there too (035-01, 035-02).
* **The assumptions of the disentanglement.** A persist record is small
  and checksummed and "can be atomically written" (paper, 3.3.3): the
  atomicity of a sector, which BergDB does not rely on (035-04, section
  3.5). An `fsync` that returns makes what it covers durable; a failed
  `fsync` is not studied. The proof of the claim on the last entry is
  published apart and was not read.
* **A log written in place.** CLSTORE's log files are preallocated, of a
  fixed size, and identifiers are written into a reserved head of each
  file with `pwrite` (paper, 4.1, Figure 3(b)): writes in place.
  BergDB's stream files are only appended to, but for one truncation,
  and deleted whole (`FileStream`'s Javadoc, "A backup by a copy of the
  files", lines 80 to 85). The mechanism as built is not an append-only
  one; its logic (section 3.5) depends on the persist record being apart
  from the entry and on whether a force comes between them, not on
  where the record is written.
* **Other units.** CTRL's entry is a command with a persist record of
  its own; the log is written in the critical path, many entries
  batched in one write (paper, 3.3.1, 4.1). BergDB's record is a
  transaction with no persist record; many records are forced together
  in one append of `FileStream`, and a large record spans several
  (section 3.5).


## 3. The findings, and what they mean for BergDB

### 3.1. Damage at rest, beside a crash

* **The paper** (paper, 2.1, 3.1, Table 2). Besides crashes, a node's
  persistent data can be corrupted by lost and misdirected writes, made
  unreadable by latent sector errors, or lost or changed by faults in
  the file system's metadata: at any place of a file, also after it was
  forced. Rare on one node, common at the scale of a large system.
* **BergDB.** R6 of 010-04: the storage owns the integrity of the bytes;
  the one expected fault is a partial append; any other damage is the
  storage's to prevent; BergDB's checks of it are a best effort; a check
  that finds damage refuses the start or fails the database (P7), and
  none repairs it. The checks, in the code:
  * each node: a CRC-32C of its bytes, checked when a record is parsed
    and when a node is read (`NodeStream.checkChecksum()`, line 403,
    from `bytesToNode()`, line 368; 027-03, section 9);
  * each record's header: the low 24 bits of a CRC-32C over the
    database's ID, the record's own position and the header's fields
    (`StoredTrans.headerCheck()`, lines 110 to 124), compared at each
    parse and in the start's walk (028-67, C3);
  * each meta block: the magic bytes, the version, its own position, the
    database's ID and the last byte 10 (`MetaBlock`'s format, lines 14
    to 40; `isOwn()`, line 262); no checksum (027-03, section 6, M1);
  * each record's commit: its last byte, 10 (`RecoverableStream`'s
    format, lines 35 to 46).
* **What the paper adds.** A model of faults that 014-01's two crash
  models (prefix interruption and unforced-tail damage, 014-01, section
  3) leave out by design: lost and misdirected writes, latent sector
  errors and faults in metadata, at any place and after a force. The
  paper takes them to be rare on one node; its case for handling them
  rests on scale and on replicas, which BergDB has not. It bears on the
  line of 2026-11-12 in sections 3.4 to 3.6: a lost write at the end of
  the last file looks as a crash's tail, and telling the two apart needs
  information that a damaged record does not hold.
* **Status.** Outside the contract (R6); a best effort.

### 3.2. An unreadable block is an error, not bytes

* **The paper** (paper, 3.3.2, 4.1). An I/O error (EIO) is caught;
  CLSTORE then fills the item's buffer with zeros, "causing a checksum
  mismatch", and so handles errors and corruptions alike.
* **BergDB.** A read that throws an `IOException` becomes a
  `StreamIoException` (`RecoverableStream.read()`, lines 1398 to 1429),
  which fails the start, or after it the storage and the database
  (`AppendOnlyStream.read()`'s Javadoc, lines 72 to 75). `FileStream`'s
  open reads the end of the last file for a run of zeros with
  `readFully` (`zeroTailLength()`, line 1997); an exception there fails
  the open (`openForRw()`, lines 1942 to 1961). No read error becomes
  bytes.
* **What the paper adds.** A contrast: in BergDB a run of zeros at the
  end of the last file is taken as bytes not written (section 3.4), so
  an unreadable block read as zeros, as CLSTORE makes it, would there be
  taken for a crash's tail.
* **Status.** Covered.

### 3.3. How the systems studied react, and how BergDB's start reacts

* **The paper** (paper, 2.3, 5.1, Table 1). The reactions of section
  1.4: NoDetection returns wrong data; Crash keeps the data and stops,
  at every restart, until a person acts; Truncate goes on and loses
  committed entries.
* **BergDB, by the paper's names** (read in the code):
  * **Truncate**, made by the start: `FileStream`'s open leaves a run of
    zeros of at most 8 MB at the end of the last file out of the stream,
    and the first append cuts it from the file (`zeroTailLength()`, line
    1997; `DbFile.cutZeroTail()`, line 2359; 028-60, part 2); recovery
    completes a record that the end of the stream cuts as an aborted
    one, by appending zeros (`RecoverableStream.walkTail()`, lines 575
    to 586; `fixLastTransactionIfNeeded()`, line 1195). The record is
    dropped from the history; its bytes stay.
  * **Crash**: the start refuses, before it writes anything, among
    others a tail that is not the stream's own records (a
    `BadTailException` from `walkTail()`, line 524), a stream with no
    valid meta block (`recover()`, line 221), a meta block that names no
    possible record (`checkLastTransSpos()`, line 1000), a file before a
    gap that is not the database's (`leftoverProblem()`, line 944), a
    record of the startup section that does not parse
    (`Db.readTransactions()`, line 1749;
    `DbStarter.validateTransactions()`, line 649), and a stream that
    begins after reclaim's cut (`Reclaim.initFromDb`, lines 1687 to
    1698). The recovery's writes are held until the start's last check
    (`Db.startInner()`, line 1557; 028-70), so a refused start has
    written nothing. Each refusal repeats at every start until a person
    acts.
  * **NoDetection until a read**: a start parses the records from the
    one that the last valid meta block names, and those of the startup
    section; before them it reads only the nodes that it loads. Damage
    elsewhere is found when a node is read and fails its checksum, which
    fails the database (R6; P7). A meta block inside a committed record
    is not read at all (`walkTail()`'s Javadoc, lines 510 and 511;
    `RecoverableStream.read()` passes over a meta block's bytes, lines
    1399 to 1404).
  * **DeleteRebuild**, in one node's form: a restore from a backup,
    which the message of a stream from 0 with no valid meta block names
    (`recover()`, lines 221 to 228).
* **What the paper adds.** Its warning on Crash applies as it stands:
  the way out of BergDB's refusals is a person who cuts the stream at
  P, and the paper calls such intervention error-prone. 028-78 gives a
  case (`StaleFirstBlockProbe`, 028-78, "How"): the cut at P, as the
  message says, loses two puts that a sync() had returned for.
* **Status.** Recorded.

### 3.4. A truncation at the first bad entry treats damage as a crash

* **The paper** (paper, 3.3.3). Discarding an entry partly written at a
  crash is safe "because the node would not have acknowledged to any
  external entity that it has written the entry"; a corrupted entry
  "could be globally committed", and discarding it loses data.
* **BergDB.** What is acknowledged is what a sync() returned for
  (`Database`'s Javadoc, "What a crash keeps", lines 96 to 100). With
  hard sync, each append of `FileStream` is forced before it returns
  (`DbFile.append()`, lines 2413 to 2420). Where the start takes a bad
  end as a crash's, read in the code:
  * **Zeros at the end of the last file**, at most 8 MB: left out and
    cut, whoever wrote them (`zeroTailLength()`). `FileStream`'s Javadoc
    names the case (lines 182 to 184): "The bound limits a silent repair
    in the case outside the contract, a power loss that destroyed
    forced bytes". A lost write leaves a block's earlier content; for a
    block new to the last file that is zeros on a device that reads
    blocks of deleted files as zeros, as F53's internal SSD did (035-02,
    section 9).
  * **A record that the end of the stream cuts**, whose header holds its
    check: completed with zeros and aborted (`tornRecordIsOwn()`, line
    790). A last file made shorter, by a crash or by a fault in its
    metadata (the paper's "fewer bytes"), gives this case or a prefix.
  * **A missing last file**: the open takes the files that are there as
    the stream (`handleExistingFiles()`, line 1304; `checkDbFiles()`,
    line 1420), and nothing in the files names the last one; the stream
    ends at the end of the file before it, and a record that reached
    into the missing file is aborted as above. `FileStream`'s Javadoc
    says it of a copy that misses a file made after its listing: the
    copy "ends as at a kill before that file" (lines 93 and 94).
  In each case, transactions that a sync() returned for are dropped with
  no error if the storage lost them. The bound: 8 MB of zeros; one
  record for a shorter file; a whole file for a missing one, a new file
  being at most about a tenth of the stream when it is made
  (`FileStream`'s Javadoc, lines 43 to 50).
* **After a refusal.** `walkTail()` stops at the first record that fails
  (`badTail()` is thrown at once, lines 569 to 613) and reads no further.
  The message says "The stream's records end at stream position P: from
  there to the stream's end, L, it holds bytes that are not its
  records", and names the way out, the cut at P (`tailRefusal()`, lines
  897 to 910). The walk has not read the bytes after the failure, so the
  sentence holds for a crash's tail and not necessarily for damage:
  where the failure is damage of forced bytes and the database's own
  records follow it, the cut at P drops them, the paper's Truncate, made
  by a person. The message names both causes: "A kill of the process
  during an append can leave such bytes ...; so can a storage that loses
  or damages bytes."
* **Status.** As R6 states it: damage outside the expected fault is the
  storage's to prevent, and within the expected fault the start's
  handling is exact. The paper's point is that the start cannot know
  which of the two it has (sections 3.5 and 3.6).

### 3.5. A persist record tells a torn entry from a damaged one

* **The paper** (paper, 3.3.3, 3.3.4, 4.1, Figure 3).
  * Ordered: an entry e_i is written and forced, then its persist record
    p_i written and forced. At a checksum mismatch of e_i: p_i absent
    means a crash during the update; p_i present, or p_i corrupted too,
    means a corruption. p_i "is checksummed and is very small; it can be
    atomically written and thus cannot be 'corrupted' due to a crash."
  * Unordered, as CLSTORE does it to save a force: e_i written, p_i
    written, one `fsync`. p_i absent: a crash, and e_i is discarded. p_i
    present: either a corruption after the `fsync`, or a crash before it
    with p_i on the disk and e_i partly written, as a file system
    "can reorder writes between two fsync operations"; a corruption if
    e_{i+1} or p_{i+1} is present; if e_i is the last entry, the two
    cannot be told apart (section 3.6).
  * With batching (paper, 4.1): the first faulty entry without an
    identifier and the entries after it are discarded; faulty entries
    before that point are marked corrupted and repaired from the other
    nodes.
  * Apart (paper, 3.3.4): "a misdirected write can corrupt both the
    item and its identifier", so identifiers are kept at the head of
    the file, at least a few megabytes from their entries; if both are
    faulty, the node crashes. The cost, with the separation's seek:
    8 to 10 % on HDD, at most 4 % on SSD (paper, 5.2).
* **BergDB, what it has** (read in the code):
  * **No record of a commit apart from the record**: the commit mark is
    the record's last byte, 10, in the record's own bytes
    (`RecoverableStream.append()` requires it, line 1456).
  * **Meta blocks**: at every multiple of 200,000 bytes, a block names
    the last record "completely written before the meta block"
    (`MetaBlock`'s format, lines 22 and 23; set after each record,
    `NodeStream.appendNodes()`, line 211); it is written in the same
    appends as the records around it (`RecoverableStream.append()`,
    lines 1486 to 1496): a persist record of many records at once,
    within 200,000 bytes of them, with no checksum.
  * **No mark of a force**: no field of a meta block or of a record
    holds a forced position or the end of an append (`MetaBlock`'s
    format; 027-03, section 8.1). 035-03, section 2.3, notes it.
  * **The unit of a force**: an append of `FileStream` is a chunk of the
    write buffer, at most half of the buffer (`BufferedStream`'s
    `flushToStream()`, lines 477 to 491); with hard sync each is forced
    before it returns, one at a time (`DbFile.append()`, synchronized,
    lines 2375 to 2420; `AppendOnlyStream`, "CONCURRENCY"). A chunk holds
    many records and meta blocks; a record longer than a chunk spans
    several.
* **BergDB, mapped.** A valid meta block of the database after bytes
  that fail a check is the paper's "p_i present". The walk begins at
  the record that the last valid block names (`recover()`, lines 238 to
  248), so a failure in that record, or in the part before the block of
  the record that the block lies in, is a failure before a valid block.
  The start refuses it with nothing written, and neither refusal says
  that a valid block follows: where the walk finds the failure (a size,
  a last byte, a header's check), with P before the block and the
  message of a crash's tail (`walkTail()`); where it is a node's
  checksum in a committed record that the walk does not parse whole,
  by the parse after the walk (`Db.readStartupPos()`, line 1641), whose
  message names no P. In the paper's terms: if the block reached the
  storage in a later append than the failed bytes, a force came between
  them, and the failure is damage; if in the same append, a crash may
  have left it. The files do not show which. The paper's rule "e_{i+1}
  or p_{i+1} present" has a form in
  BergDB with hard sync only: any byte of the database's that a later
  append wrote shows that the earlier append was forced. 035-03's bound
  (section 2.3), that wrong bytes further back than one largest append
  from the end are damage of forced bytes, is that rule by distance; it
  rests on per-append forcing and on the bound of an append. With
  forcing off (`FileStream(dir, false)`, the Core API only) no such rule
  holds.
* **What the paper adds.** The published conditions under which a log
  tells a torn tail from damage, and their price: a persist record apart
  from its entry, small and written atomically; and either a force
  between the two, or a later entry. BergDB's commit mark is inside its
  record, and its meta block within 200,000 bytes of what it names.
* **Status.** BergDB has no such disentanglement; under R6 it needs
  none. Open for 035-03 (section 5, questions 2 and 4).

### 3.6. The last entry cannot be told apart

* **The paper** (paper, 3.3.3). "The inability to disentangle the last
  entry when its persist record is present is not specific to CLSTORE,
  but rather a fundamental limitation in log-based systems": in ext4's
  journal with asynchronous commit, a corrupted last transaction is
  taken as a crash's, "possibly losing data". CLSTORE marks such an
  entry corrupted and leaves it to the distributed recovery, which
  discards it only if it was never committed.
* **BergDB.** What the paper calls the last entry is BergDB's last
  append: bytes that the storage lost or damaged after a force, at the
  end of the stream, look as an append that was never forced. 035-03,
  section 2.3, says so ("What cannot be told apart"); in the code, the
  start takes the end of the last record that passes its checks as the
  stream's end, and no byte of the files names the durable length
  (section 3.5).
* **What the paper adds.** That no log escapes the ambiguity with a
  persist record alone, and that one machine can do little about the
  corrupted entry once it is known (paper, 3.3.3). It bears on the line
  of 2026-11-12: at the stream's end the line between a torn tail and
  damage cannot be drawn from the bytes; what a database of one node
  chooses is what it does with the ambiguous end: take it as a crash's,
  refuse, or keep it for a person.
* **Status.** Recorded; 035-03's candidate (section 2.3) accepts the
  loss within a bound.

### 3.7. A faulty entry cannot be skipped

* **The paper** (paper, 3.4.1, 3.4.2). "faulty commands cannot be
  skipped and later applied when they are fixed; such out-of-order
  application would violate safety"; discarding a faulty entry with the
  entries after it is safe only for an entry known to be uncommitted,
  "because entries are committed in order".
* **BergDB.** 014-01, section 5: "startup may retain A and B, but
  cannot retain D merely because D's checksum passes: D may depend on
  C"; a record points to nodes of earlier records (027-03, section
  14.1). In the code a start uses no committed record after one that
  fails a check: the walk and the iteration over the records throw at
  the first failure (`walkTail()`; `NodeStream.TransIterator.next()`,
  lines 560 to 622; `StoredTrans.parse()`). One case passes: a record
  whose last byte is 0 is an aborted record, skipped whatever its
  content (`TransIterator.next()`, lines 602 to 616); `walkTail()` takes
  it as one where its header holds its check (lines 622 to 625).
  Damage that turns the last byte of a committed record in the stream's
  middle into 0 makes it an aborted record, and the records after it are
  taken; only the record that a start begins at must be committed
  (`TransIterator.next()`, lines 609 to 615). Aborted records are made
  by recovery after a crash and stay in
  the stream's middle (014-01, section 4), so an aborted record before
  valid ones is no sign of damage. What a start then builds was not
  traced here.
* **What the paper adds.** The rule, as BergDB states it already; and
  that the paper keeps the mark that an entry was written apart from the
  entry, where BergDB's commit mark, the one mark that every walk
  believes, is inside the record.
* **Status.** The rule holds, but for a damaged last byte. Open
  (section 5, question 6).

### 3.8. Faults in metadata: missing, shorter and longer files

* **The paper** (paper, 3.1, 3.3.2, 5.1.3, Table 2, Table 5(b)). A fault
  in the file system's metadata can remove a file or change its length.
  CLSTORE detects a missing file by the error at its open, and a file of
  "fewer or more bytes" because its log files are preallocated and of a
  fixed size; it crashes the node at such a fault, judged acceptable as
  metadata blocks are far fewer than data blocks. The original systems
  at times did not detect such faults and went on, unsafe in 36
  (LogCabin) and 192 (ZooKeeper) of 1,000 cases.
* **BergDB** (read in the code, `FileStream.checkDbFiles()`, lines 1420
  to 1499): the files' names in order; a file that begins before the end
  of the file before it is refused; every file but the last must be a
  multiple of 100,000 bytes long, else the open is refused; a file that
  begins after the end of the one before it marks a gap, and the files
  before it are leftovers, each checked by its first meta block before a
  cut deletes it (`RecoverableStream.leftoverProblem()`, line 944); a
  stream that begins after reclaim's cut is refused
  (`Reclaim.initFromDb`, lines 1687 to 1698). So a file before the last
  made shorter or longer is refused, unless it was cut to a multiple of
  100,000, a gap (refused if the stream needs its bytes, else deleted at
  the next cut; 035-04, section 3.6). The last file has any length:
  * longer, by zeros: left out if at most 8 MB, which is the right
    result for a size grown over blocks never written; else walked, as a
    cut record or refused;
  * longer, by other bytes: refused (028-67, C1 and C3), or taken in
    028-78's case;
  * shorter, or missing: taken as a crash's end (section 3.4).
  A last file that cannot be opened for appends fails the open
  (`openForRw()`, lines 1917 to 1925).
* **What the paper adds.** A file of a fixed size makes its length a
  check. BergDB's files grow, and the last file's length is the
  stream's end, which a fault in the metadata can change with no sign.
* **Status.** Files before the last: covered by refusal. The last file:
  open (section 5, question 5).

### 3.9. An entry's identity and its place

* **The paper** (paper, 3.3.1, 3.3.4, 3.4, Figure 4). An entry is
  identified by ⟨epoch, index⟩, not by its index alone: two leaders of
  two epochs can write different entries at one index, and a node
  reports its faulty entry as ⟨epoch 2, index 3⟩ where the leader holds
  another entry at index 3 (paper, 3.4, Figure 4(a)(ii)). The identifier
  holds the entry's offset too, so that the entries after a faulty one
  can be walked. Misdirected writes are a named cause of corruption
  (paper, Table 2).
* **BergDB.** Since 028-67's C3 a record's header holds a check over the
  database's ID and its own position (`StoredTrans.headerCheck()`), and
  a meta block holds both (`MetaBlock.isOwn()`, line 262). A header or a
  meta block that a misdirected write puts at another place, or that a
  lost write leaves from an older file at other positions, fails these
  checks where a start or a parse reads it. A node's checksum covers its
  bytes, not its place (`NodeChecksum`; 027-03, section 9), so a node
  at another place passes (028-67, "Found, not covered by C3"; taken
  with 028-77's review). 028-78's deleted copy is a later history of the
  same database at the same positions, with the same ID: two records at
  one position from two histories. In the paper's terms it is two
  entries at one index from two epochs, which the paper tells apart by
  the epoch; BergDB's check holds no such value, and 028-78's option (b)
  names one.
* **What the paper adds.** Misdirected writes as a reason for a check of
  the place, beside stale tails; and the epoch as the paper's way to
  tell two histories apart at one position.
* **Status.** Headers and meta blocks covered; nodes and 028-78 open,
  with 028-77 (section 5, questions 7 and 8).

### 3.10. Small critical metadata in two copies

* **The paper** (paper, 3.3.1, 3.3.3, 4.1). The metainfo is unique to a
  node and cannot be taken from another; CLSTORE keeps two checksummed
  copies of it, and writes it, as snapshots, to a temporary file that it
  renames, so that a crash never leaves it partly written.
* **BergDB.** The database's ID is kept outside the stream too, in
  `created.txt` (the Pub API), with the date of the creation
  (`Db.startInner()`, line 1607); the stream holds it in every meta
  block (028-67, C3). A start compares `created.txt`'s ID with the
  stream's first meta block before every other check of the stream,
  and again with the ID that recovery took (`Db.startInner()`, lines
  1507 and 1525 to 1530; `refuseCreatedTxtOfAnotherDatabase()`, line
  2013). `created.txt` is written by a rename after a force (035-04,
  section 3.6).
* **Status.** Covered; nothing new for 035-03.

### 3.11. The distributed recovery, and a later replication

* **The paper** (paper, 2.3, 3.4, Figure 2). A node that truncates its
  log locally, then leads with lagging nodes, makes the loss the
  cluster's. CTRL discards an entry only when a majority shows it never
  committed.
* **BergDB.** No replica today. 035-03, section 2.3: only forced bytes
  are replicated, so that a replica never holds a longer stream than the
  primary (Frans, 2026-11-28). The paper's Figure 2 is the other side of
  that rule: a node whose log is shorter than what was committed must
  not become the source of the others.
* **What the paper adds.** When replication is designed (032), a replica
  is a correct copy from which damage could be repaired, and the paper
  gives a published protocol for it; out of scope here.
* **Status.** Not applicable today (section 5, question 10).


## 4. BergDB's reading of the tail at a start, mapped to the paper

What a start does with the end of the stream, on `main` at `203ba91d`,
in the order of `Db.startInner()` (line 1501), each step with what the
paper says of it and what the step cannot tell apart.

### 4.1. The files

* **What it does.** `FileStream`'s constructor takes the directory's
  lock, lists the files and checks their names, order and lengths
  (`handleExistingFiles()`, line 1304; `checkDbFiles()`, line 1420); the
  stream is the files after the last gap. In the last file,
  `zeroTailLength()` (line 1997) reads backwards from the end, at most 8
  MB and one byte, for a run of zero bytes, left out of the stream if it
  is at most 8 MB and not the whole of the stream's only file. The last
  file is forced (`OPEN`) and its directory forced; nothing is changed
  (`openForRw()`, lines 1927 to 1939).
* **The paper.** CLSTORE's checks of files: errors at the open, and
  lengths against a fixed size (paper, 3.3.2).
* **The end it gives.** The last file's length less the run of zeros.
* **Not told apart.** Zeros that a crash left from zeros of a lost write
  or of a size grown by a fault; a shorter or missing last file from a
  crash before its bytes (sections 3.4 and 3.8).

### 4.2. The meta blocks

* **What it does.** `RecoverableStream.readFirstMetaBlock()` (line
  1592): the first valid block at or after the first position must hold
  its own position, and its ID is the stream's; other bytes or another
  version before it are refused (`BadMagicBytes`,
  `VersioningStreamException`). `readLastValidMetaBlock()` (line 1531):
  from the last block within the length backwards, the first that is
  valid and holds its own position and the stream's ID
  (`readOwnMetaBlock()`, line 1860); the others are passed over.
  `checkLastTransSpos()` (line 1000) checks the record it names, and
  `checkLeftovers()` (line 928) the files before a gap.
* **The paper.** The meta block is a persist record of many records
  (section 3.5). The search backwards passes over a block that a crash
  cut, a block of zeros and a damaged block alike: a damaged last block
  makes the start take the block before it, 200,000 bytes earlier, and
  walk from there.
* **Not told apart.** A block that a crash cut from a block damaged
  after a force: neither has a checksum to fail.

### 4.3. The walk of the tail

* **What it does.** `walkTail()` (line 524), before anything is
  written: from the record that the last valid block names, forward by
  the records' sizes, reading only. Each size is 5 or more and each
  whole record's last byte 0 or 10; with the Core's check
  (`StoredTrans.RECORD_CHECK`, line 161) each committed record's header
  holds its check, and the header of a record that the end cuts holds it
  or begins one followed by zeros (`tornRecordIsOwn()`, line 790); a
  meta block after the last valid one, in a record whose content the
  walk does not read or right after a whole record, holds zeros or the
  database's own begin (`foreignBlock()`, line 706); the stream's last
  committed record, and the committed record before the first that
  fails, are parsed whole. At the first failure: a `BadTailException`
  with the cause, P and the way out (`badTail()`, line 825;
  `tailRefusal()`, line 897).
* **The paper.** The checksum test of each entry (paper, 3.3.2). At a
  mismatch the walk refuses, the paper's Crash, and does not truncate;
  its message presumes a crash's tail (section 3.4).
* **The end it gives.** The end of the last record that is one, or the
  start of the record that the end of the stream cuts.
* **Not told apart.** A failure before the last valid meta block from
  one after it: the walk refuses both alike, with P at the end of the
  last good record and the message of a crash's tail (section 3.5).

### 4.4. The completion, held

* **What it does.** `complete()` (line 263): `fixMetaBlockIfNeeded()`
  (line 1356) completes a meta block that the end cuts, as one that is
  not valid; `fixLastTransactionIfNeeded()` (line 1195) completes the
  record that the end cuts: the missing bytes of its size field
  (`transHeaderFixBytes()`, line 1245), then zeros, its last byte 0. The
  writes are held in memory until `writeRecovery()` (line 281), which
  `Db.startInner()` calls after its last check (line 1557).
* **The paper.** The paper's Truncate, made by appending: the torn
  record leaves the history, its bytes stay (014-01, section 2,
  "correction by appending").
* **Not told apart.** A record cut by a crash from a committed record
  whose end the storage lost (section 3.4).

### 4.5. The startup section

* **What it does.** `Db.readStartupPos()` (line 1641) parses every
  committed record from the one that the block names to the end (header
  check, node checksums) and checks its startup position
  (`checkStartupPos()`, line 1728); `readTransactions()` (line 1749)
  parses every committed record from the startup position to the end;
  `DbStarter.validateTransactions()` (line 649) requires positions and
  times to increase; then the rerun, the startup distance's KV and
  reclaim's state. Any failure throws, and nothing has been written.
* **The paper.** The checksum test of the entries that the start reads;
  a refusal is the paper's Crash.
* **Not told apart.** Nothing at the end: damage found here is refused
  as damage, but for an aborted record skipped (section 3.7).

### 4.6. After the start

* **What it does.** A node read from the stream is checked
  (`NodeStream.bytesToNode()`, line 368; `checkChecksum()`, line 403);
  a failure fails the database (R6; P7). Bytes never read are never
  checked.
* **The paper.** NoDetection until a read; CLSTORE too checks an item
  by its checksum when it reads it (paper, 3.3.2).

### 4.7. In short

* **The end.** The end of the last record that passes the walk, in the
  files that the open finds, less a run of zeros of at most 8 MB at the
  end of the last file.
* **What is cut or dropped.** The run of zeros, cut from the file at
  the first append (`FileStream`); a record that the end of the stream
  cuts, aborted by appending zeros (`RecoverableStream`). Nothing else
  is removed or rewritten.
* **What is refused, with nothing written.** Other bytes after the last
  good record, among them a meta block of other bytes, another version,
  place or database where the walk reads one (C1, C3, 028-79); a
  stream with no valid meta block, or whose first block is of another
  version or not BergDB's; a file of a bad name or length before the
  last; a file before a gap that is not the database's; a stream that
  begins after reclaim's cut; a record of the startup section that
  does not parse.
* **What it cannot tell apart.** A crash's tail from forced bytes lost
  at the end (zeros, a shorter or missing last file); a failure before
  the last valid meta block from one after it; a damaged meta block
  from a cut one; a committed record whose last byte became 0 from an
  aborted one.


## 5. Open questions for 035-03

Each is a question that the paper does not settle for BergDB.

1. **The ambiguous end.** Bytes lost or damaged after a force at the
   stream's end cannot be told from an append never forced (sections
   3.4 and 3.6). Does the contract state that such a loss is dropped
   with no error, and within which bound for each case: 8 MB of zeros,
   one record for a shorter last file, a whole file for a missing one?
2. **A mark of a force.** The paper tells a torn entry from a damaged
   one by a persist record apart from the entry, with a force or a
   later entry between them (section 3.5). BergDB's files hold no mark
   of a force or of an append's end. Does the model need the
   distinction beyond the end at all (R6: a best effort), and if it
   does, from which information: a mark written after each force, the
   meta blocks, or 035-03's bound of one largest append (section 2.3)?
3. **The refusal's P.** The walk stops at the first record that fails;
   the message says that the bytes from P to the end are not the
   stream's records and names the cut at P (section 3.4). Where the
   database's own records or a valid meta block follow P, the cut drops
   them. Does a refusal say whether such records follow, so that the
   person who cuts knows that the case may be damage, not a crash?
4. **A failure before the last valid meta block.** The start refuses it
   as it refuses a crash's tail (sections 3.5 and 4.3). In the model, is
   it damage of forced bytes, as when the block reached the storage
   after a force, or a crash's tail, as when the block was in the same
   append; and does the start need to tell them apart?
5. **A missing or shorter last file.** A fault in the file system's
   metadata that removes the last stream file or shortens it (paper,
   Table 2) is taken as a crash's end, with no error (sections 3.4 and
   3.8). In the fault model, or a stated limit?
6. **The commit mark inside the record.** A committed record whose last
   byte damage turns into 0 is skipped as aborted, and the records after
   it are taken (section 3.7). What does the start build then, and is
   the case in the model or a stated limit?
7. **Misdirected writes and the nodes' place.** C3 refuses a header or a
   meta block at another place; a node is not tied to its place
   (028-67's finding, decided with 028-77). The paper names misdirected
   writes as a cause of corruption. Is the nodes' place judged against
   misdirected and lost writes as well as against stale tails?
8. **Two histories at one position.** 028-78's case is, in the paper's
   terms, two entries at one index from two epochs, which the paper
   tells apart by the epoch (section 3.9). Does 035-03 state 028-78's
   case in these terms when it chooses among (a), (b) and (c)?
9. **Rates.** The paper gives no rates of its own (section 1.2). Does
   035-03 need figures for latent sector errors and silent corruption,
   to weigh R6's best effort, and from which of the studies it cites?
10. **A replica as a source of repair.** When replication is designed
    (032), is a replica a source from which a damaged primary is
    repaired, under the paper's rule that only an entry known never to
    have committed is discarded (section 3.11), or a standby only?


## Log

2026-11-30. Created at Frans's request (035-03, a reading after 035-04).
The paper read in full, in the USENIX proceedings' version; the code
read on `main` at `203ba91d`, not run. Sections 1 to 5: the paper in
brief, its limits, eleven findings with BergDB's evidence and status,
the start's reading of the tail mapped to the paper, and ten open
questions.
