035-environments
================

Created 2026-11-26 by Frans Lundberg. Status: open.

The environments that BergDB runs in, examined on their own: the
operating system, the file system, the disk and the JVM, for what
BergDB relies on. Frans created it on 2026-11-26, from 031-02's
finding F1 (a kill of a writing process on macOS left zeros within a
file's length; 028-60): BergDB's promises of durability, startup and
pauses rest on assumptions about the machine under it, which so far
were tested only through BergDB and found broken by chance.

The work here does not depend on BergDB's code: it tests the
environment with programs of its own, in ways that matter to BergDB.
Its results feed BergDB through other items: the storage contract
(014-01, section 7) and its provider `FileStream`, 027-14 (storage),
and 028 entries where BergDB must cope with what an environment does,
or a limit stated in the documentation.


Scope
=====

* **Correctness**: does the environment keep what BergDB assumes? After
  a kill of the process, a file is a prefix of what was appended;
  forced bytes survive; a force reaches the disk (on macOS, `fsync`
  against `F_FULLFSYNC`); truncation, renaming and deletion of files;
  whether a directory needs a sync. Later, a power loss (a virtual
  machine stopped hard).
* **Performance**: the latency of a force, write throughput, random
  reads cold and warm, the page cache, and the JVM's pauses by
  collector: the numbers behind P1 (010-01) and the startup bounds
  (007). Timing results are kept apart from correctness results, as
  in BergDB's tests (028-23).
* **Environments**: F53 (macOS, APFS, Apple silicon, its internal SSD)
  and s1 (Linux on a virtual private server) first. Others, such as
  Windows and Android, when there is a need (Frans, 2026-11-26: not
  now).


Rules
=====

* **The probes live here**, in the subitem that uses them: small Java
  programs of one file each that use no BergDB code, run with `java
  Probe.java` (the JDK's source-file mode, no build), so that any
  machine with a JDK runs them. AGENTS.md puts experiments in items,
  not in `java/`. A probe that becomes a standing check of BergDB (a
  step of `week.sh`, or of the release checklist, 034-02) moves to
  `java/` when that is decided.
* **Each environment is described** where its results are: the
  machine, the operating system and its version, the file system, the
  disk, the JDK; results without them cannot be compared.
* **A finding says** what was seen, how often, how to reproduce it,
  what is known of its cause and what is a hypothesis, and what it
  means for BergDB, with the item or 028 entry that takes it on.


Files
=====

* [035-01](01-zero-tail-after-kill/readme.md): zeros within a file's
  length after a kill of a writing process (macOS, APFS; 031-02, F1):
  the cause, and whether other systems do it.
* [035-02](02-stale-bytes-after-kill/readme.md): a deleted file's bytes
  within a file's length after a kill (APFS; 035-01, section 7): on
  F53's internal SSD too or not, and what a start of BergDB does with
  an older stream file's records inside the last file.
* [035-03](03-storage-model.md): the storage model, what BergDB may
  take for granted from append-only storage: what append-only means for
  the stream and for the files, the faults a crash may leave by
  environment, and a fault model for the storage contract (014-01,
  section 7), from which 028-77 is decided. Started 2026-11-30, in
  2026.7, directed by Frans; its first step is 035-04; notes of
  2026-11-28 in its section 2.
* [035-04](04-paper-all-file-systems.md): a reading of Pillai et al.,
  "All File Systems Are Not Created Equal" (OSDI 2014), for 035-03:
  what the paper finds of what file systems keep after a crash, what
  each finding means for BergDB's code and assumptions, and the open
  questions for 035-03.
* [035-05](05-storage-units.md): storage units, a concept for 035-03:
  the stream appended in units of one or more whole transactions, each
  forced before its append returns; what follows from it for the
  contract, a start, positions, replication and encryption, and what
  is open. Nothing decided.
* [035-06](06-paper-fsync-failures.md): a reading of Rebello et al.,
  "Can Applications Recover from fsync Failures?" (ATC 2020), for
  035-03: what file systems do when a force fails, what BergDB's code
  does at each of its forces when one throws, and the open questions
  for 035-03.
* [035-07](07-paper-protocol-aware-recovery.md): a reading of
  Alagappan et al., "Protocol-Aware Recovery for Consensus-Based
  Storage" (FAST 2018), for 035-03: its model of storage faults, how a
  log can tell a crash's torn tail from damage, how BergDB's start
  reads the tail, and the open questions for 035-03.
* [035-08](08-paper-crashmonkey.md): a reading of Mohan et al.,
  "Finding Crash-Consistency Bugs with Bounded Black-Box Crash
  Testing" (OSDI 2018; CrashMonkey and ACE), for 035-03: the paper's
  36 bugs, where a file system lost what an fsync had covered, each
  set against BergDB's file operations; the method, and what running
  it on BergDB would take; the open questions for 035-03.
* [035-09](09-survey-log-tails.md): a survey for 035-03 of how
  SQLite, LevelDB, RocksDB, PostgreSQL, Kafka and etcd (LMDB as a
  contrast) tell real records from other bytes at a log's end, from
  their documents and source code; BergDB today by the same questions;
  twelve mechanisms compared; the open questions for 035-03.
* [035-10](10-storage-units-proposal.md): a proposal of one way
  forward with storage units (035-05), from a study of the code: a
  unit is an append of whole records, forced; each record gets a check
  of all its bytes, in today's padding; a start takes the whole
  records and has the provider end the stream there, in `FileStream`
  by a new file, with no truncation; P2 stands. Two stages, eight
  decisions for Frans. Stage 1 chosen by Frans on 2026-12-07 (its
  section 10), built on a branch; a unit marked in the stream is left
  open.
* 035-11: the design of 035-10's stage 1 before the code:
  `FileStream`'s open with generations, checked by an executable
  model; the anchor after a cut of the front; the creation's rules;
  the build in packages. In work since 2026-12-07 on the local branch
  `035-s1-design`; not on `main` yet.
* [035-12](12-stage-1-build/readme.md): the record of stage 1's
  build: one file a step, the branches, what is done and what is
  left. Stage 1 is not on `main`.


Log
===

2026-11-26. Created (Frans), with 035-01.

2026-11-26. 035-02 created (Frans).

2026-11-26. 035-01, section 12: the zero-tail cut that BergDB makes
(028-60, part 2; Frans's decision).

2026-11-28. 035-03 created (Frans), with 028-77; not started.

2026-11-28. 035-03: its file renamed to `03-storage-model.md` (Frans);
notes of a discussion in its section 2.

2026-11-30. 035-04 created (Frans): a reading of Pillai et al., OSDI
2014, as the first step of the storage model, which Frans placed in
release 2026.7 that day (031).

2026-11-30. 035-05 created (Frans): the concept of storage units.

2026-11-30. 035-06 created (Frans): a reading of Rebello et al., ATC
2020, the second reading for 035-03.

2026-11-30. 035-07 created (Frans): a reading of Alagappan et al., FAST
2018, the third reading for 035-03.

2026-11-30. 035-08 created (Frans): a reading of Mohan et al., OSDI
2018, the fourth reading for 035-03.

2026-11-30. 035-09 created (Frans): the survey of log tails.

2026-11-30. 035-10 created (Frans): a proposal of one way forward
with storage units.

2026-12-07. 035-10: Frans chose stage 1, built on a branch (its section
10). 035-11 (the design) and 035-12 (the build's record) registered by
lead-1207 (006-39).
