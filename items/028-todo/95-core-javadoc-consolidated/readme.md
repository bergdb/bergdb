028-95. Implement: the Core API's Javadoc consolidated
======================================================

Status: built on the branch `028-95-javadoc-core`, not landed; for Frans
to read.
Kind: Implement. Frans: to read the branch and decide whether it lands.
Created 2026-11-30 by Frans Lundberg.

What: the Javadoc of BergDB's Core API (the public types of `bergdb.core`
that code outside the package uses, and their public members) gone
through after the Pub API's (028-94): shorter and consolidated, each
statement of the contract stated in full once, in its home, and cited
from the other places; nothing of the contract lost, weakened,
strengthened or changed. Comments only.

Why: Frans finds the Javadoc sometimes too long and not consolidated
(2026-11-30). It grew by many separate decisions and fixes, each adding
paragraphs where it applied, so that a fact was stated in several
places, in different words. On the two APIs (Frans, 2026-11-09): the Pub
API is stable and preferred; the Core API is low-level, less stable,
less safe and mostly internal.

Done when: the Core API's list established and written here; every
statement of its Javadoc in [inventory.md](inventory.md), with its
places before and its home after; the Javadoc rewritten, `Db` first;
the stripped sources identical before and after; `java/before-commit.sh`
prints `BEFORE COMMIT OK`; a doclint run without new warnings; Frans
reads the branch and decides whether it lands.


## 1. The Core API

How it was established (2026-11-30, on `main` at d5270cc8):

* Db's class comment names it ("The Core API"; 020-27, Q1).
* The types of `bergdb.core` imported outside the package, counted over
  `java/src`, `java/src-dev`, `java/stress` and `java/bench`; then the
  members of those types that `bergdb.pubimp` (its testers left out),
  the demos (`java/src-dev/bergdb/demo`, `java/stress/core-build`,
  `java/stress/release-jar`) and the user apps (`java/stress/apps`)
  call: 40 files.
* README.md does not name the Core API's members; 027 names it in
  027-03, 027-11 and 027-01's `levels.md`, which add no member.

The list, in `bergdb.core`:

* `Db`: MAX_OPERATIONS, MAX_KEY_BYTES, MAX_TRANS_KEY_BYTES,
  MAX_VALUE_BYTES, MAX_TRANS_BYTES; builder(), trans(), start(), stop(),
  close(); execute(Trans), execute(Trans.Builder); getOne(), getMany(),
  getTrans(), newGetData(), newGetMany(); sync(SyncLevel), sync(long,
  SyncLevel); currentTime(); getFirstAvailableLookupTime(),
  getFirstAvailablePos(), getStreamLength(), getDurableLength();
  getStartupDistance(), setStartupDistance(), getRetainDuration(),
  setRetainDuration(), maintain(int), setReclaimInternalFraction(),
  getInternalFraction(), getCacheSizeIndicator(),
  setCacheSizeIndicator(); getTransactionCount(), getKvCount(),
  getReclaimIterationCount(), getGetOpCount(),
  getLastTransPosOfLastValidMetaBlock(), printDag().
* `DbBuilder`: mainStream(), stream(), clock(), systemClock(),
  cacheSizeIndicator(), id(), createdTxt(), build(), start(); its test
  members are internal.
* `Trans`: tt, tpos, lastPos, nextPos, and for a key transformation kvs
  and writeKeyHashes; `Trans.Builder` and all its public methods
  (putLongKey() and deleteLongKey() internal, but called by
  `bergdb.pubimp`).
* `KeyTransformation`, `ValueTransformation`, `Kv` (getKey(), setKey(),
  for a key transformation).
* `StoredTrans` as getTrans() gives it (tt, tpos, lastPos,
  getValueNodes()), `StoredValueNode` (getKey(), getValueNode(),
  isCopy()), `StartInfo`.
* The exceptions of `bergdb.core` that the Javadoc names:
  `InternalDataException`, `RerunException`, `DbStoppingException`.
* `DbConstants.INTERNAL_PREFIX` and `INTERNAL_PREFIX_SKEY`.

Of the Core API outside `bergdb.core`, not in this entry's scope (the
files are not changed): GetData, GetMany and its stop conditions, Kvt,
Keys (`bergdb.dag`); FileStream and MemoryStream (`bergdb.stream`);
SyncLevel and the exceptions of `bergdb.pub.util`, which are the Pub
API's (028-94). Used by `bergdb.pubimp` but internal by Db's class
comment: Db.internal() and Db.Internal, lookupTime(), TestClock and
CoreTestClock, DbUtil.


## 2. Figures

Javadoc lines of the public and protected members, before (d5270cc8)
and after (the branch's head), by a script that counts each `/** */`
block before a public declaration; Db's without its internal members
(Internal, ExecuteData, Aux, TestHooks, getAccessData(), internal(),
ReadSync, WriteLock, lookupTime(), checkNodes()), 177 lines both before
and after:

* Db: 1,012 to 975 (-37), in 40 comments; the class comment 319 to 302.
* DbBuilder: 162 to 157 (-5).
* Trans: 276 to 269 (-7).
* KeyTransformation: 37 to 36; ValueTransformation: 42 to 40;
  DbConstants: 12 to 13; RerunException: 5 to 6.
* Unchanged: Kv 19, StartInfo 11, InternalDataException 7,
  DbStoppingException 5, StoredTrans 141, StoredValueNode 50.
* In all: 1,779 to 1,729 (-50, 2.8 %).

The longest comments, before and after: Db's class comment 319 and 302;
start() 82 and 82; maintain() 70 and 70; getTrans() 68 and 67;
execute(Trans) 68 and 64; getOne() 46 and 41; setStartupDistance() 45
and 40; Trans.Builder's class comment 42 and 36; setRetainDuration() 41
and 40; getMany() 35 and 32; ValueTransformation.transform() 35 and 33;
KeyTransformation.transform() 32 and 31.

Why so little: most of the long text is either one statement in its
home, or text that this entry keeps as it is (section 5). Of Db's
public Javadoc, 234 lines were last changed from 2026-11-27 on (git
blame): maintain() whole, most of start(), getTrans()'s copies,
currentTime()'s limit, the L9 bullet, "Errors". This entry keeps all of
them but for two re-wrapped passages: the texts after Frans's decisions
(028-74, 028-75, 028-89, 031-06), and the fixes of 028-66 to 028-90
written beside them, which Frans may open to the same consolidation.
The text on durability (stop(), close(), sync(), "Db shutdown",
start()'s creation) is kept too. The rest had fewer repetitions than its
length suggests: the class comment's long sections ("Keys and values",
"Keys and the layers above", "Limits") are the homes of their
statements, which the methods already cited.


## 3. Principles applied

* A home for each statement: the class comment for what concerns the
  whole API (Core API, opening, keys and values, threads, optimistic
  transactions, settings, the layers above, limits, errors, shutdown),
  the method's comment for what concerns that method; the other places
  say it in a clause and cite the home by its section's name (Db,
  "Limits") or by the method, as the Javadoc did before. Three
  `{@link}`s were added in Db's class comment (DbBuilder,
  setStartupDistance(int), close()); they resolve.
* One new section, Db's "Settings": the home of 010-01's P2 as it
  applies to the setters, which four setters stated in four ways.
* A method's comment starts with what it does: getOne(), getMany(),
  execute(Trans), builder(), trans(), KeyTransformation.transform() and
  ValueTransformation.transform() got such a first sentence or had it
  reworded.
* History that a caller does not need ("until 028-13 ...", "until
  2026-11-12 ...", "until 005-35 ...", 020-27's former behaviours)
  removed, every citation of an item, a principle or a rule kept beside
  the statement it supports.
* Kept as they are, but for a wrapped line: the texts written from
  2026-11-27 after Frans's decisions, and the text on durability.
* The terms of the code kept; no term invented or renamed.


## 4. Found

Fixed, as trivial and certain (each in [inventory.md](inventory.md)):

* Db.builder() said it creates "a Db.Builder"; the class is DbBuilder
  (BT1).
* DbBuilder.start() had two Throws with no condition; now "As
  Db.start()" (DB11).
* KeyTransformation.transform() cited Db's "Threads" for the conflict of
  a write hash; the conflicts are in "Optimistic transactions" (KT2).
* DbConstants.INTERNAL_PREFIX said that the Core Layer does not enforce
  the prefix; since 024-37 the Core refuses a caller's write at the keys
  that it writes itself, "/#i/-sd" and "/#i/dreclaim/" (Trans.coreKey,
  Db.checkCoreKeys; Db's "The Core's own keys are refused"). It now says
  so, with the citations (DC2).
* Typos: DbBuilder.createdTxt() "(of possible)", ValueTransformation
  "DB.execute()".

Not fixed, for Frans:

* Db.maintain()'s `@throws IllegalDbStateException, DbStoppingException,
  DbFailedException` names three exceptions in one tag: doclint's
  "unexpected text" error at that line, before and after (section 7).
  The text is 028-83's and 028-90's (2026-11-28 and 29), which this
  entry keeps; three tags, or the names in the text, would fix it.
* Db.maintain()'s `@throws StreamIoException` ends with history, "Until
  bergdb 028-83 also at a stop, "Storage is closing."", in kept text.
* StreamChecksumException's class comment has "a an data integrity
  checksum"; the type is not in the Core API's list, so not changed.
* No contradiction between two places of the same statement was found;
  the statements checked against the code (the buffer time of 50 ms,
  StorageManager.DEFAULT_BUFFER_TIME; the retain duration's second,
  Reclaim.checkRetainDuration; setCacheSizeIndicator() on a database
  that is not active, Eviction.setBudget(Db, long); a Trans run again,
  Db's comment of the KVs that a refusal leaves; no builder method for
  the internal fraction) hold.


## 5. Left alone, and why

* Db.maintain(), most of Db.start(), getTrans()'s paragraph of the
  copies, currentTime()'s second paragraph, getTransactionCount(),
  setRetainDuration()'s refusals, execute()'s Throws of 028-83, the L9
  bullet and the L9 calls of Trans.Builder, DbBuilder.createdTxt()'s
  text of 028-81 and 028-88, Db's "Errors" and "Threads": written from
  2026-11-27 after Frans's decisions (`git log -p --since=2026-11-27`
  over Db.java, DbBuilder.java and Trans.java; 028-75, 028-89, 028-74,
  028-83, 028-90, 031-06, 031-08). Kept sentence by sentence; two were
  only re-wrapped (setRetainDuration()'s refusals, execute()'s list of
  DbException's refusals, the words checked by a script).
* The text on durability, under review in 035-03 and 035-10: kept, no
  repetition in it was exact. Where it lives after this change, for the
  rewrite after 035's decisions:
  * Db's class comment, "Errors" (transactions that a sync() returned
    for are safe) and "Db shutdown" (what a Db that is not stopped
    writes and loses);
  * Db.start() (the creation durable at the first sync; the recovery's
    writes held until the last check; the refusals of 028-66, 028-81,
    028-88);
  * Db.stop() (every returned transaction written and forced; the
    thread that is not a daemon) and Db.close() (waits; reports a failed
    flush or an earlier storage failure);
  * Db.sync(SyncLevel) and Db.sync(long, SyncLevel);
  * Db.setStartupDistance() (a crash inside the call or after the
    record);
  * DbBuilder.createdTxt() (created.txt written whole after the
    creation's records are durable) and DbBuilder.stream() (the buffer
    time);
  * Trans.lastPos (sync up to it).
* The class comment's long sections stay long: each is the home of its
  statements, which the methods cite. Shortening them further would
  move the contract out of the Javadoc, for example the heap figures of
  "Keys and values" (024-08) or the Pub API's keys of "Keys and the
  layers above" into an item: Frans's decision, not this entry's.
* The accounts of algorithms in setStartupDistance() (the take and its
  deadline) and setRetainDuration() (how commits pace reclaim): kept.
  027-10, the take's part of 027, is a stub, and the pacing is what a
  caller needs to know of when space comes back.
* The internal members of Db (Internal, ExecuteData, Aux, TestHooks and
  the rest), Trans's package-private fields and Listener, DbBuilder's
  test members, StoredTrans's and StoredValueNode's comments of the
  format, the testers and the internal classes: out of scope.
* Kv, StartInfo, InternalDataException, DbStoppingException: short and
  without repetition.


## 6. How to read the change

In a clone with the branch, from the repository's root:

    git log --oneline d5270cc8..028-95-javadoc-core
    git diff d5270cc8 028-95-javadoc-core --stat
    git show e44d3707      # Db
    git show 53f2a462      # DbBuilder
    git show 99b53a09      # Trans.Builder
    git show 40677894      # the transformations, DbConstants, RerunException
    git diff --color-words d5270cc8 028-95-javadoc-core -- java/src

[inventory.md](inventory.md) lists each statement with its places
before and its home after; its marks say which were repeated, reworded
or kept.


## 7. Gates

Run in a clone of the branch on 2026-11-30:

* Comments only: every changed Java file, at d5270cc8 and at the
  branch's head, stripped of its comments (`//`, `/* */` and `/** */`,
  outside string, text-block and char literals) and of the lines then
  blank, compared byte for byte by `cmp`: identical for all 7 files. A
  test of the check: one changed character of code in a copy of Db.java
  made it report a difference. `git diff --stat` and `git diff -w
  --stat` agree (no change of whitespace alone).
* Doclint: `javadoc -Xdoclint:all,-missing -sourcepath java/src
  bergdb.core`, over the unchanged and the changed sources: the same 8
  errors and no warning in both (the messages compared without line
  numbers), among them Db.maintain()'s (section 4).
* `java/before-commit.sh`: see the Log.


Log
---

2026-11-30. Registered and built by an agent of lead-1130 on the branch
`028-95-javadoc-core` (from main's d5270cc8), beside 028-94's agent on
the Pub API. Commits e44d3707 (Db), 53f2a462 (DbBuilder), 99b53a09
(Trans.Builder) and 40677894 (the transformations, DbConstants,
RerunException); comments only; the inventory and this readme. Gates on
the branch's code (40677894): the stripped sources identical for the 7
files; doclint the same 8 errors before and after, no warning;
`BEFORE COMMIT OK (74 s)` (unit 1,787 tests, f 98, demos 14), twice.
