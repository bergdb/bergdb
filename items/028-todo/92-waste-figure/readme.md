028-92. Implement: an in-memory figure of the stream's waste, in the Core API
============================================================================

Status: parked until the storage model is decided (035-03, 028-77),
not in 2026.7 (Frans, 2026-11-30); designed 2026-11-30, section
"Design"; not built. It takes 028-75's (c) as far as feedback to the
application goes. Kind: Implement. Frans: decision (the method's name
and form, and the release).
Created 2026-11-30 by Frans Lundberg.

What: the Core API (`bergdb.core.Db`) gets a method that tells how
much of the stream kept is waste: the bytes of nodes that the state no
longer reaches (replaced and deleted values, replaced key nodes and
index nodes). The figure is kept in memory, not in the stream. With
`getStreamLength()` and `getFirstAvailablePos()`, the application uses
it to decide whether a `maintain(budget)` call is worth making.

Why: `maintain()` gives the application no feedback on how much work
is needed or how useful a call was (Frans, 2026-11-30, 09:52). A call
after any write of the application's begins a pass that rewrites the
live data (028-75): in 031-06's review probe, a put of 1 byte was
followed by 4.4 MB of the calls' writes at 20,000 keys and 31.9 MB at
100,000 keys, the stream kept unchanged. The database's own rule cannot
use such a figure without a change of the record format (028-75's
design, section 2), and Frans decided on 2026-11-30 (10:37) that no
runtime state is stored in each record, for performance and
simplicity, and that the deterministic stream (P2) stays; state in
memory that is not deterministic, which the application can query, is
allowed.

The rules (Frans, 2026-11-30):

* In the Core API first (10:44): the Core API may change faster than
  the Pub API (bergdb 010; the Core API is low-level and less stable);
  the Pub API may take it later.
* Not in the stream, and the database's own decisions (when a commit or
  a `maintain()` call begins a pass) do not read it, so that the stream
  stays a function of the application's actions (P2).
* An option (11:23): store the figure, or what it needs, in the meta
  block, whose overhead is limited and well known (128 bytes every
  200,000; 73 of them reserved, zero, in version 156; 027-03, section
  6). What the meta block holds is in the stream, so it must be a
  function of the stream (P2), and a new field is a change of the meta
  block's version (the stream format, Frans's). With the live bytes in
  the stream at each meta block, a start would have the figure without
  the lower bound of the design's (a), and the database's own rule
  could read it too (028-75's (c), which needs the live bytes in the
  stream, not in each record). Not designed.

The questions for the design:

* What is counted, and how exact it is. After a restart, a start reads
  only the meta block, the startup section and the last record (007),
  so the figure is unknown or an estimate until a pass's scan; the size
  of a replaced or deleted value not in memory needs a read of its size
  field, or an estimate.
* Its cost: on a commit (the writer's sums, under the write lock), in
  memory, and at a start.
* The method's form: a number of bytes, or an object with the figure
  and how exact it is.

Frans: decision: the method's name and form, and the release, from the
design's options.

Done when: the design is written here with its options and a
recommendation; Frans has chosen; the method is built on `main` with a
test, `before-commit.sh` green. The entry may move to 017 or to an item
of its own (Frans, 2026-11-30).

First step: Frans's choice among the design's options (section
"Design", 3 and 1); then the build on a branch, with the tests of its
section 4.


Design (2026-11-30)
-------------------

By an agent of lead-1130. A prototype (`probes/prototype.diff`, on
`main` at 408cd4eb) and `probes/SpaceProbe.java` compare the figure with
an exact walk of the state (028-65's `Census`) after a fill, calls of
`maintain()` until five in a row write nothing ("a rest"), overwrites
(some with larger values), deletes, restarts, writes without calls;
the runs in `runs/` (`probes/run.sh`), bytes only. Nothing is on `main`.

### 1. What is counted

* S, the stream kept: `getStreamLength() - getFirstAvailablePos()`.
* V, the live bytes: the state's value nodes and key nodes, each at its
  size when written (027-03, sections 11.1 and 12), written yet or not:
  028-75's V, 028-65's `Census.live()`. Top nodes, the records' own
  bytes, meta blocks and fill are not live.
* The waste: S - V, at least 0; V is larger while key nodes wait in
  memory below the startup distance (after a fill of 20,000 keys at sd
  50 MB, S 3.15 MB, V 3.62 MB). It holds the versions that the retain
  duration still keeps, and what a pass leaves: S is 1.07 to 1.54 V
  after a pass (028-75, section 6), more with 028-89's key nodes.
* The writer keeps VQ, the live bytes at or after q, the stream's length
  when the start ends (0 for the start that creates the database): the
  values stored at or after q and the key nodes dirty or stored at or
  after q. Under the write lock, in Db's node listener and PeWriter:
  * a value put or copied: + its size; a value stored at or after q that
    a put or a delete replaces: - its size;
  * a key node made: + its size; klongs appended to a node counted: + 16
    each; a node not counted that gets dirty (appended to, on the path,
    or by a step's touch): + its size; a node counted that the writer
    replaces: - its size;
  * the take, eviction and the cut: nothing.
* VQ is V once a cut at or after q is decided: every live byte is then
  stored at or after the cut (027-13, section 3: REWRITES, LIVEBELOW).
  For a created database q is 0 and VQ is V from the start.
* Exact: the key nodes (the writer changes only nodes in memory), the
  values put and copied, an old value in memory. Not known: the size of
  an old value that eviction took out. Two ways:
  * (r1) read its size field, the node's first 4 bytes at the position
    its leaf names (027-03, section 9), under the write lock: exact.
  * (r2) estimate it: a put's old value at the new value's size (exact
    for a copy and for a value of the same size), a delete's at the mean
    size of the values counted; the figure is then marked an estimate,
    and its error stays until the next restart.
* Such values are few: the warm-ups before the write lock read a
  commit's keys (`Db.warmup`) and the next step's KVs
  (`Maintenance.warmup`). With a cache budget of 2 MB at 100,000 and
  200,000 keys, the prototype found 3.45 million old values in memory
  and read 8,174 (0.24 %): reclaim's row and table, which no warm-up
  reads, and keys evicted after their warm-up.
* After a restart, VQ begins with the bytes of the state's dirty key
  nodes: a walk from the space root through dirty nodes only, in memory
  (a node with a dirty node below it is dirty). Not the got-dirty lists:
  they may hold a node that a step's touch made dirty and its
  transaction replaced (the prototype counted one, 288 bytes, before it
  walked). Until the first cut at or after q, VQ is a lower bound of V
  and S - VQ an upper bound of the waste. The options:
  * (a) the figure marked a lower bound until that cut;
  * (b) an estimate from the last done row's rewritten: stale by every
    write since that pass, of no use after a commit's iteration (028-75,
    section 3);
  * (c) a scan on request of the key nodes and each value's size field,
    a read for each one not in memory; never at a start (007).
* Complete again: a pass that `maintain()` begins after the restart
  cuts at its own start, at or after q, in the probe at the first rest
  after a write; without calls, at the cut of the second commit's
  iteration begun after the restart (its pCut the first one's pStart).

Recommendation: (r1) and (a): the figure is exact, or a lower bound
from a restart to the next cut; two states, and the reads are rare.

### 2. The cost

* Per commit, under the write lock, in memory: an addition and a
  comparison for each value and key node that the writer makes, appends
  to, replaces or makes dirty; for a put or delete of a key with a value,
  the old value's pointer in its leaf (a binary search of the live list,
  or in PE's short way a search of at most B klongs) and its length;
  with (r1), a read for an old value not in memory.
* Memory: a few counters in Db, no field in a node or a value. At a
  start: the walk of the dirty key nodes, in memory. The method takes the
  write lock, as `getStreamLength()` does.
* No change of the stream or record format, and no effect on what the
  database writes: Reclaim and the writer decide nothing by the figure,
  and (r1)'s read changes no node in memory. Measured: the same actions
  on `main` and on the prototype, with (r1) and with a cache budget of
  2 MB, give the same stream kept, by its CRC-32, at each of 46
  reports (`runs/same-main.txt`, `runs/same-proto.txt`).
* Time: not measured (functional runs); in the build, `timing.sh`'s CORE.

### 3. The method's form

* (f1) `long getWaste()`: S - V, or -1 while V is a lower bound: no
  figure from a restart to the next cut, and none of the live bytes.
* (f2) `long getLiveBytes()`: V; the application computes S - V with
  `getStreamLength()` and `getFirstAvailablePos()`, three calls.
* (f3) `StreamSpace getStreamSpace()`: a value object of one moment,
  taken under one lock: `kept` (S), `live` (V, or VQ), `exactness`
  (`EXACT` or `LOWER_BOUND`; with (r2) also `ESTIMATE`, with the number of
  values estimated) and `waste()`, kept - live and at least 0, an upper
  bound when live is a lower bound. The Pub API can take it as it is.

Recommendation: (f3), `getStreamSpace()` and `StreamSpace` (the
stream's bytes); or `getSpaceInfo()` and `SpaceInfo`, as `StartInfo`.
An application calls `maintain(budget)` when the waste is over its
threshold, then until a call writes nothing, so that the pass is cut:

    StreamSpace s = db.getStreamSpace();
    if (s.waste() > Math.max(s.live, 400_000)) {
        long length;
        do {
            length = db.getStreamLength();
            db.maintain(1000);
        } while (db.getStreamLength() != length);
    }

A small write then begins no pass (028-75's cost under its rule (a),
the rule on `main`). After a restart waste() is an upper bound: the
calls begin a pass, whose cut makes the figure exact. Where 028-89's key
nodes stay (up to 6.6 V after a pass in 028-65), the waste stays over V;
until 028-89 is fixed, the application compares with what its last rest
left.

### 4. Tests, and the prototype's figures

* No eviction (`runs/none.txt`; 2,000 to 200,000 keys, values of 0 to
  40 bytes up to 0 to 2,000, sd 1 MB and 50 MB): 93 reports `EXACT`,
  each equal to the walk to the byte; 45 lower bounds, from a restart to
  the next cut, 0 to 99.97 % below V.
* A cache budget of 2 MB (`runs/budget*.txt`; 100,000 keys of 0 to 400
  bytes, 200,000 of 0 to 40): (r1) 32 reports `EXACT`, equal to the
  walk; (r2) 32 estimates, 1.80 % below V to 1.36 % above: the
  overwrites with larger values left the figure 70,716 bytes low (0.19 %
  of V), and the error stayed, 68,121 bytes or 1.80 % of V after the
  deletes of 90 %. Eviction's values schedule (`runs/values*.txt`): (r1)
  exact, (r2) at most 488 bytes off.
* After a restart: complete at the first rest after a write; no rest of
  the runs (126) ended with a lower bound. Without calls: complete after
  15 to 26 rounds of overwrites of 10 % of the keys (the stream 7.5 to
  10.0 MB longer, sd 1 MB); 50 rounds after the deletes of 90 % at 2,000
  and 20,000 keys (0.2 to 2.0 MB) left it 0.8 to 2.0 % below V.

Tests in the build:

* A unit test: after puts, overwrites, deletes, a pass and its cut,
  `EXACT` and equal to a walk of the state; after a restart
  `LOWER_BOUND`, at most the walk; after the next cut `EXACT` again;
  with a large value and Eviction's values schedule, by (r1)'s reads.
* The audit (`Audit.check`, test-only) compares an exact figure with
  the walk, in every test and level script that runs it.
* The gates' digests unchanged; `before-commit.sh` green.

Frans: to choose the form and name ((f3) recommended), the size of a
value not in memory ((r1) recommended), the figure after a restart ((a)
recommended), and the release.

Log
---

2026-11-30. Registered by lead-1130, from Frans's decisions of 10:37
and 10:44 (006-38).

2026-11-30. Designed (section "Design"), by an agent of lead-1130:
(f3) `getStreamSpace()`, (r1) and (a) recommended; a prototype on a
branch of a clone (`probes/prototype.diff`), measured with
`probes/SpaceProbe.java` against an exact walk (`runs/`): exact to the
byte where complete, the same stream as `main`; the prototype passes
`before-commit.sh` (BEFORE COMMIT OK). Not built.

2026-11-30. Frans (11:23): storing the figure in the meta block is an
option, its overhead limited and well known; noted under the rules.

2026-11-30. Parked until the storage model is decided, not in 2026.7
(Frans, 12:24): the storage model may change what the figure counts and
where it is kept. The design and the prototype's branch (cbd60815)
stay. It takes what is left of 028-75's (c) as far as feedback to the
application goes (Frans, 12:23; 028-75 closed).
