# 006-40 Day work, 8 December 2026

Created 2026-12-08 by Frans Lundberg. Status: open. The plan for the
lead's day of 2026-12-08 (lead-1208), a Tuesday: the plan, the
decisions, the progress and the outcome. The way of working is
013-04's (the lead).


## 1. The request

* lead-1208 started at 13:20 and took over from lead-1207, which
  closed at 13:30 (006-39, section 7). `main` at `cd071ea9`, clean,
  equal to `origin/main`; its code is `e0e0a67b`'s: `NIGHT OK` and
  `WEEK OK`, no known bug. No agent and no detached run was alive.
* Stage 1 of 035-10 is whole on the local branch `035-stage1`
  (`cf235423`, not pushed). What waits for Frans is 006-39's section 5,
  18 points, carried here unchanged.
* The C clone is the repository bergdb-c since 2026-12-07, private on
  GitHub since 2026-12-08. Frans asked on 2026-12-08 that it is
  prepared for going public while it is private.
* The week's usage was 2 % at 13:20, the limit 50 %.


## 2. The plan

1. **bergdb-c, prepared for going public.** The parts that need no
   decision of Frans, by two agents in clones, on branches, with the
   C gate where code or scripts change; the lead reads the diffs and
   lands them on bergdb-c's `main`:
   * the local paths in the current files replaced: the stress
     scripts' default output directory becomes one under `build/`,
     the readme and the items name no path outside the repository;
   * a short top of `readme.md` for a visitor: what it is, its state,
     how to build and test it, its relation to bergdb;
   * a statement of what is not ported and of the released bugs of
     2026.6 that are in C or not checked in C, from its report (004);
   * a reading pass of all text by the rules of a public repository
     (decisions and facts, no conversation, no private data), with
     the clear cases fixed and the rest listed.
2. **Stage 1 of 035-10**: nothing starts before Frans's word on
   006-39's section 5.


## 3. Decisions

The lead's (class 1):

* 13:25 Two agents for part 1, with disjoint files: the readme, the
  scripts and the code's comments (Opus high, with the C gate); the
  items (Opus xhigh, text only). Nothing is pushed by an agent.

Waiting for Frans (class 3), besides 006-39's section 5:

1. bergdb-c's licence file.
2. Whether bergdb-c's history is rewritten to remove the local paths
   in it. They show a directory layout only; 42 of the commits are in
   bergdb's public history already.
3. Whether bergdb-c's items 001 to 003, written as briefs for agents,
   are reworded, kept as they are, or left out.
4. bergdb-c's version tags, and the moment it becomes public.
5. A Linux machine for bergdb-c's build and test run, and for stage
   1's checks (006-39, section 5, point 12).


## 4. Progress

* 13:20 lead-1208 started; lead-1207's hand-over read and checked
  against the repositories (`035-stage1` at `cf235423`, bergdb-c's
  `main` at `f17bc76`, equal to its origin).
