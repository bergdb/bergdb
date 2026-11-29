028-65. Investigate: a database not written to keeps several times its live values
==================================================================================

Status: done (2026-11-29): measured on main (2026-11-28); the cause and a
fix to try are 028-89. Kind: Investigate. Frans: none.
Created 2026-11-26 by Frans Lundberg.

What: a database written only while its stream is below twice the
startup distance, then left to `maintain()`'s calls, keeps the stretch
of its one reclaim iteration for good: the values rewritten, and the
index nodes that the calls' takes wrote there, most of them replaced
since. 031-03, section 9.3: `IdleShapeProbe 3000 2 100 50000000 20`
(3,000 values of 100 bytes overwritten 20 times, sd 50 MB, 40 R of
calls) keeps 3,256 kB under 031-03's design and 3,245 kB on `main`, 7.0
times the stream of the same values put once. A space cost, not a
released bug: no promise of the README or the Javadoc is broken (the
Javadoc promises about 400 kB only for an emptied database; Frans,
2026-11-26).

Why: the space amplification of a database not written to, the stream
kept over its live bytes, is what an application that calls
`maintain()` while idle expects to come down. For a database not
written to for longer than R, the stream kept beyond the live bytes is
exactly what reclaim could give back (031-04, section 2).

Done when: kept / live measured on `main` and on the design of
`maintain()` that Frans chooses (031-04, the study of `maintain(int
budget)`, whose passes cut at their own start, is expected to remove
it): the review's case and a sweep of sizes, value sizes, node sizes
and startup distances; if the chosen design leaves a ratio well above
about 2 after its calls, the cause and a fix as a 028 entry, or the
reason it stays, written here.

First step: 031-03, sections 9.3 and 7 (`IdleShapeProbe`); 031-04's
measurements of 9.3 (asked of its study).


Measured on main, 2026-11-28
----------------------------

On `main` at 78b05863, where `maintain(int budget)` (031-04) and one
record an action (031-06) are, and on 028-75's prototype of its rule
(c1) on the same commit. Bytes only (functional); the files are in
`probes/` and `runs/`.

### 1. The probes and the commands

* `probes/Census.java`: what the stream kept holds, record by record
  from the first available position: value nodes, key nodes and top
  nodes, each live or not, the records' own bytes, and the meta blocks
  and the fill. Live is the state at L0: its value nodes and its key
  nodes at their written size, by the walk of 028-75's `exactLive()`,
  done in the probe so that it runs on `main`'s jar. kept/live below is
  the stream kept over that. With `-Dcensus.records=true`, a line a
  record (position, startup pos, key node bytes, value bytes).
* `probes/IdleShapeProbe.java` (031-04's, with the census and `-Dns`)
  and `probes/LiveProbe.java` (028-75's, with the census, `-Dns`, and
  `-Dlive.empty=true` for a last phase that deletes the last 50 keys);
  `probes/M.java`, 031-04's shim.
* The sweep, from the repository's root after `java/build.sh`:

      sh items/028-todo/65-idle-db-space-amplification/probes/sweep.sh OUT java/build/bergdb.jar both

  and on the prototype (`main` with 028-75's `probes/prototype.diff`
  applied, built), its (c1) with M2' and k = 2:

      sh items/028-todo/65-idle-db-space-amplification/probes/sweep.sh OUT JAR both \
          -Dproto.x=true -Dproto.knum=4 -Dproto.m=true

* The grid of IdleShapeProbe (486 runs; `runs/idle-main.txt`,
  `runs/idle-c1.txt`): 300, 3,000 and 30,000 keys of 2, 12 and 30
  segments, values of 0, 100 and 1,000 bytes, sd 10 kB, 1 MB and 50 MB,
  node sizes 8, 14 and 30, 5 and 20 rounds of overwrites, then 40 R of
  calls of `maintain(100)`.
* The grid of LiveProbe (42 cases of 7 phases; `runs/live-main.txt`,
  `runs/live-c1.txt`): 2,000 keys of 100 bytes; 20,000 of 20, 100 and
  1,000; 200,000 of 20 and 100; 100,000 of 1,000; sd 100 kB, 1 MB and
  50 MB; node sizes 8 and 30; after each phase (the fill, one put of a
  byte, overwrites of 10, 30 and 100 % of the keys, deletes of 90 %,
  deletes of all but 50), calls of `maintain(1000)` a second apart
  until five in a row write nothing.
* Larger, at sd 50 MB and node size 30 (`runs/large-main.txt`): 500,000
  and 1,000,000 keys of 20 bytes and 1,000,000 of 100, with LiveProbe's
  phases; and with `-Dlive.empty=true`, 1,000,000 and 200,000 keys of 20
  bytes.
* Record by record (`runs/stretches.txt`, `probes/stretch.py`): five
  cases, each summed by the stretches of the pass.
* Left out, to keep the sweep short: budgets other than 100 and 1,000,
  more than 1,000,000 keys, values over 1,000 bytes, startup distances
  between 1 MB and 50 MB, restarts between the calls. The sweep ran in
  about 25 minutes.

### 2. The figures

The review's case, `IdleShapeProbe 3000 2 100 50000000 20`:

| Where                        | kept     | live   | kept/live | kept/twin |
|---|---|---|---|---|
| main, 2026-11-26 (031-03)    | 3,245 kB |        |           | 7.01      |
| main, 78b05863, node size 30 | 1,053 kB | 638 kB | 1.65      | 2.28      |
| the same, (c1) prototype     | 1,053 kB | 638 kB | 1.65      | 2.28      |
| main, node size 8            | 2,352 kB | 623 kB | 3.78      | 4.78      |

The twin, the same values put once, keeps 462 kB: its values (444 kB),
not its key nodes, which stay in memory below the startup distance; so
kept/twin overstates the amplification, and kept/live is the measure.
At node size 30 the 1,053 kB are 445 kB of live values, 193 kB of live
key nodes, 373 kB of key nodes no longer in the state, 25 kB of the
records' own bytes and 14 kB of dead values. No call wrote in the last
20 R, in this run or in any other of the sweep.

The sweeps on `main`; the cases whose stream kept is below 400 kB are
left out (there the floor of about 200 kB after a pass decides, as the
Javadoc of `maintain(int budget)` says):

* IdleShapeProbe: 357 of 486 runs keep 400 kB or more; the median of
  kept/live is 1.44, 1.33 and 1.25 at node sizes 8, 14 and 30; with
  values of 1,000 bytes at most 1.44. 34 runs are above 2, all with
  values of 0 or 100 bytes, 32 of them at sd 50 MB and 2 at sd 1 MB
  (2.65 and 2.04, values of 0 bytes, node sizes 8 and 14). The largest:
  30,000 keys of 2 segments, values of 0 bytes, node size 8, sd 50 MB,
  20 rounds: 19,078 kB kept, 2,889 kB live, 6.60, of which 15,158 kB are
  key nodes not in the state. At node size 30 the largest is 2.87, the
  same case.
* LiveProbe: 244 phases keep 400 kB or more. After the fill, the put and
  the overwrites of 10 and 30 % of the keys: 1.06 to 1.96. After the
  overwrites of all keys: up to 2.15 (20,000 keys of 20 bytes, node size
  8, sd 50 MB). After the deletes of 90 %: 1.07 to 1.63 at sd 100 kB and
  1 MB; at sd 50 MB up to 6.19 (20,000 keys of 20 bytes, node size 8:
  1,575 kB kept, 254 kB live), 4.87 at 200,000 keys of 20 bytes (13.1 MB
  kept, 2.7 MB live, 9.5 MB of key nodes not in the state), 3.46 at
  node size 30. After the deletes of all but 50, at sd 50 MB and node
  size 8: 949 kB and 711 kB kept, about 15 kB live.
* Larger, sd 50 MB, node size 30: 500,000 keys of 20 bytes 1.36 to 1.56
  after the fill and the overwrites, 3.29 after the deletes of 90 %
  (15.2 MB kept, 4.6 MB live); 1,000,000 keys of 20 bytes 1.38 to 1.51,
  also after the deletes; 1,000,000 of 100 bytes 1.22 to 1.29. With 50
  keys left: 873 kB (500,000 keys), 1,754 kB (1,000,000 of 20 bytes),
  1,801 kB (1,000,000 of 100). Emptied, the last 50 deleted too: 25 kB
  and 8 kB.
* On the (c1) prototype, the same picture. In IdleShapeProbe the same 33
  runs are above 2 with more than 400 kB over the live bytes, the same
  largest (6.60). In LiveProbe 11 phases (main: 10), all at sd 50 MB, up
  to 13.62 after the deletes of 90 % (20,000 keys of 20 bytes, node size
  8; main 6.19): (c1) began no pass after the earlier phases, and more
  index nodes waited in memory when the deletes' pass began. Where (c1)
  begins no pass, the stream kept stays within its floor, as designed.

### 3. The cause

Where kept/live is well above 2, the excess is key nodes, not values:
in each run above 2 with more than 400 kB over the live bytes, 83 to 96
% of that excess is key nodes no longer in the state. The census record
by record (`runs/stretches.txt`) places them after the pass's pStart, in
the stretch that its cut keeps:

* **The take of the records before the pass, in the pass's records.**
  M1 begins a pass once the startup pos has reached a, the application's
  last record. The records of M4's take before the pass, between a and
  pStart, leave index nodes dirty in their own got-dirty sets, and the
  pass's records take them: their startup pos is still before pStart. After the
  deletes of 90 % at 200,000 keys of 20 bytes, node size 8, sd 50 MB,
  the startup pos was 26.4 MB before pStart when the pass began; the
  pass's 170 records hold 5.5 MB of key nodes, none in the state (its
  second record: 600 kB of key nodes beside 8 kB of copies). At 30,000
  keys of 0 bytes, node size 8: 9.7 MB of key nodes of the 19.1 MB kept.
* **The take to pEnd and pSafe.** After the last step the calls take to
  pEnd and then to pSafe (027-13, section 1.5): 4.3 MB of key nodes in
  22 records in the case above, 3.0 MB of them not in the state; in the
  review's case at node size 30, 363 kB in 3 records, 177 kB not in the
  state. After pEnd no step runs, so these are nodes that a later take
  wrote again or that left the state.
* **A pass that copies little.** With 50 keys left of 1,000,000, the
  pass is one record of 544 bytes; the take to pEnd and pSafe, mostly of
  the records of M4 before it (the startup pos 9.4 MB before pStart),
  then writes 1.72 MB of key nodes, 1.71 MB of them not in the state:
  1,754 kB kept for 14 kB live. An emptied database has no such nodes
  left (25 kB).

So the amplification is large where many index nodes wait in memory
when the calls begin: a startup distance large against the stream (sd
50 MB, the default, with streams of up to a few times it), small values
(0 to 100 bytes, where the index is as large as the values), small
nodes, and mass deletes. At sd 100 kB and 1 MB kept/live stays at or
below 1.78 in LiveProbe and 2.65 in IdleShapeProbe; with values of
1,000 bytes at or below 1.59 and 1.44.

### 4. The judgment

* The review's case is fixed on `main` by 031-04's pass that cuts at its
  own start: 1,053 kB, 1.65 times its live bytes (3,245 kB on
  2026-11-26).
* Ratios well above 2 stay, at sd 50 MB with small values and after
  mass deletes: up to 6.6 in IdleShapeProbe, 6.2 after the deletes of
  90 %, and about 1.75 MB kept for a few kB live at 1,000,000 keys with
  50 left. No promise of the Javadoc is broken: `maintain(int budget)`
  states a floor of about 200 kB after a pass, and no bound over the
  live data.
* 028-75's (c1) does not remove them: it changes when a pass begins,
  not what a pass leaves. A database not written to begins the same pass
  under both rules and keeps the same stretch. It bears on (c1)'s k:
  where a pass leaves more than k times V, the next small write begins a
  pass again; 028-75's section 6 measured 1.07 to 1.54 after a pass at
  sd 1 MB, and at sd 50 MB a pass leaves up to 13.6 after deletes.
* The fix to try needs no format change: M1 begins a pass only once the
  take has also taken the records of M4 before it, so that the nodes
  they keep dirty are written before pStart and dropped by the cut; and
  the take to pEnd and pSafe in fewer, larger records. 028-89 holds it,
  to prototype and measure. It touches the calls' end by construction
  (RB-006, RB-007) and 027-13, so it is not a one-line change; not built
  here.


Log
---

2026-11-26. Registered by lead-1126, from 031-03, section 9.3 (Frans:
a 028 entry, not a released bug).

2026-11-28. Measured on main (78b05863) and on 028-75's (c1) prototype:
the review's case 1.65 (1,053 kB); above 2 at sd 50 MB with small
values and after mass deletes, up to 6.6, from the key nodes that the
takes write after the pass's start; (c1) the same. The entry moved from
a file into this directory; the cause and the fix to try are 028-89.
Status measured on main.

2026-11-29. Done: its "Done when" met (measured on `main`, the cause and
a fix to try as 028-89); closed by lead-1127.
