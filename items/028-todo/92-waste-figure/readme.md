028-92. Implement: an in-memory figure of the stream's waste, in the Core API
============================================================================

Status: open (design). Kind: Implement. Frans: decision (the method's
name and form, and the release).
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

First step: the design, by an agent of the lead (2026-11-30), with no
code on `main`.


Log
---

2026-11-30. Registered by lead-1130, from Frans's decisions of 10:37
and 10:44 (006-38).
