#!/bin/sh
# The test of gate.sh's history check, its step 5 with a BASE (bergdb 028-98, item 8),
# on scratch repositories in a temporary directory, with a stand-in for lake: each
# repository has a copy of gate.sh, two pinned files and their pin file, and a history
# made for the case. Written 2026-12-07. Functional; a few seconds; needs no Lean.
#
# The cases: a pin in the same commit passes; a pin one commit late on the first-parent
# line fails; a branch merged with its pin in a later commit of the branch passes; a merge
# that brings a pinned file's change without the pin fails, though a later commit pins it;
# a merge whose first parent is the branch with the late pin fails (its commits are on the
# line); an octopus merge whose branches bring the change and the pin apart passes (one
# change); a BASE that is not a commit fails; a failed git rev-list, and a failed git diff
# of a commit, fail; a repository in a path with spaces passes.
#
# Usage: sh lean/contract/test/gate-history.sh. Runs each case with /bin/sh, and with dash
# if it is installed. Prints GATE HISTORY OK, or the failures and GATE HISTORY FAILED.
gate=$(cd "$(dirname "$0")/.." && pwd)/gate.sh
T=$(mktemp -d "${TMPDIR:-/tmp}/gatehist.XXXXXX") && T=$(cd "$T" && pwd -P) || exit 1
trap 'rm -rf "$T"' EXIT
realgit=$(command -v git)
fails=0

mkdir -p "$T/bin"
cat > "$T/bin/lake" <<'EOF'
#!/bin/sh
case "$*" in
    build*) exit 0 ;;
    "env lean Axioms.lean") echo "'A.t' depends on axioms: [propext]" ;;
    "env lean Statements.lean") echo "lean/contract/A.lean" ;;
esac
EOF
cat > "$T/bin/git" <<EOF
#!/bin/sh
# Fails a call whose arguments hold \$FAIL_GIT.
if [ -n "\$FAIL_GIT" ]; then
    case "\$*" in *"\$FAIL_GIT"*) echo "git: failed by the test" >&2; exit 128 ;; esac
fi
exec "$realgit" "\$@"
EOF
chmod +x "$T/bin/lake" "$T/bin/git"
PATH=$T/bin:$PATH
export PATH

# repo DIR: a new repository with gate.sh, A.lean, Axioms.lean and the pin file, committed
repo() {
    mkdir -p "$1/lean/contract" && cd "$1" || exit 1
    git init -q && git config user.email t@example.org && git config user.name t
    cp "$gate" lean/contract/gate.sh
    echo "theorem t" > lean/contract/A.lean
    echo "#print axioms A.t" > lean/contract/Axioms.lean
    pin
    git add -A && git commit -q -m base
}
# pin: writes the pin file for the two pinned files
pin() {
    shasum -a 256 lean/contract/A.lean lean/contract/Axioms.lean > lean/contract/statements.pin
}
# change MSG: a change of A.lean, committed without the pin
change() {
    echo "-- $1" >> lean/contract/A.lean && git commit -q -am "$1"
}
# pinned MSG: the pin file brought up to date, committed
pinned() {
    pin && git commit -q -am "$1"
}
# expect NAME OK|FAILED [TEXT] [SHELL]: gate.sh BASE in the current repository
expect() {
    out=$(${4:-sh} lean/contract/gate.sh "$base" 2>&1)
    last=$(echo "$out" | tail -1)
    if [ "$last" = "GATE $2" ] && { [ -z "$3" ] || echo "$out" | grep -q -F -- "$3"; }; then
        echo "ok   $1 (${4:-sh})"
    else
        echo "FAIL $1 (${4:-sh}): expected GATE $2${3:+ and \"$3\"}"; echo "$out" | sed 's/^/     /'
        fails=$((fails + 1))
    fi
}

shells=sh
command -v dash > /dev/null && shells="sh dash"
for sh in $shells; do
    R=$T/$sh
    LATE="commits that changed pinned files without"

    repo "$R/same"; base=$(git rev-parse HEAD)
    echo "-- x" >> lean/contract/A.lean && pinned "x and its pin"
    expect "the pin in the same commit" OK "" $sh

    repo "$R/late"; base=$(git rev-parse HEAD)
    change x; pinned "the pin late"
    expect "the pin a commit late" FAILED "$LATE" $sh

    repo "$R/merged"; base=$(git rev-parse HEAD)
    git checkout -q -b topic; change x; pinned "the pin late"
    git checkout -q -; git merge -q --no-ff topic -m merge
    expect "a merge with the pin later in its branch" OK "" $sh

    repo "$R/unpinned"; base=$(git rev-parse HEAD)
    git checkout -q -b topic; change x
    git checkout -q -; echo other > other.txt; git add other.txt; git commit -q -m other
    git merge -q --no-ff topic -m merge; pinned "the pin after the merge"
    expect "a merge without the pin, pinned later" FAILED "$LATE" $sh

    repo "$R/topicfirst"; base=$(git rev-parse HEAD)
    git checkout -q -b topic; change x; pinned "the pin late"
    git checkout -q -; echo other > other.txt; git add other.txt; git commit -q -m other
    git checkout -q topic; git merge -q --no-ff - -m "merge, the topic first"
    expect "a merge whose first parent is the topic" FAILED "$LATE" $sh

    repo "$R/octopus"; base=$(git rev-parse HEAD)
    git checkout -q -b a; change x
    git checkout -q -b b "$base"; git show a:lean/contract/A.lean > "$T/a.lean"
    cp lean/contract/A.lean "$T/keep.lean"; cp "$T/a.lean" lean/contract/A.lean; pin
    cp "$T/keep.lean" lean/contract/A.lean; git commit -q -am "the pin alone"
    git checkout -q -; git checkout -q master 2> /dev/null || git checkout -q main
    git merge -q --no-ff a b -m octopus > /dev/null
    expect "an octopus merge, the change and the pin on two branches" OK "" $sh

    repo "$R/badbase"; base=no-such-commit
    expect "a BASE that is not a commit" FAILED "BASE no-such-commit is not a commit" $sh

    repo "$R/revlist"; base=$(git rev-parse HEAD)
    change x; pinned "the pin late"
    export FAIL_GIT=rev-list
    expect "a failed git rev-list" FAILED "failed, the history not checked" $sh
    FAIL_GIT="^ "
    expect "a failed git diff of a commit" FAILED "failed, the history not checked" $sh
    unset FAIL_GIT

    repo "$R/path with spaces"; base=$(git rev-parse HEAD)
    echo "-- x" >> lean/contract/A.lean && pinned "x and its pin"
    expect "a path with spaces" OK "" $sh
done
echo
if [ $fails = 0 ]; then echo "GATE HISTORY OK"; else echo "GATE HISTORY FAILED: $fails"; exit 1; fi
