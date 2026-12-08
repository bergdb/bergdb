036-03. Fix: build.sh needs unzip and does not say so
=====================================================

Status: open. Kind: Fix. Frans: none.
Created 2026-12-08 by Frans Lundberg.

What: `java/build.sh` checks the release jar with `unzip` (the entries'
list and the manifest). On a machine without it the build prints
`unzip: not found` and `BUILD FAILED`, and so does every script that
builds. Neither `build.sh`'s header nor `java/readme.txt` names `unzip`
among what the build needs.

Why: found on 2026-12-08 on a Linux server (Ubuntu 26.04, where `unzip`
is a package of its own and was not installed), at the first run of
`java/before-commit.sh` of stage 1's checks there (006-40, section 4).
macOS has `unzip`.

Frans: none.

Done when: `build.sh` says at its start, in one line, that `unzip` is
missing when it is (before it compiles), and its header and
`java/readme.txt` name `unzip` among the requirements; or the jar's
checks use the JDK's `jar` tool and need no `unzip`.
`java/before-commit.sh` prints `BEFORE COMMIT OK`.

First step: read `build.sh`'s release checks, and choose between the
message and the JDK's `jar tf` and `jar xf` by which keeps the checks
as they are.


Log
---

2026-12-08. Registered by lead-1208, from the run of stage 1's checks
on Linux.
