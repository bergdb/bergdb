#!/bin/sh
# bergdb 028-92: how the runs in ../runs/ were made, from the repository's root on branch
# 028-92 (the prototype: Db.getStreamSpace(), StreamSpace; also probes/prototype.diff on main
# at 408cd4eb), after java/build.sh. OUT is a directory for the classes.
# Usage: [MAINJAR=jar of main] sh items/028-todo/92-waste-figure/probes/run.sh OUT
# Kind: functional (bytes only).
OUT=${1:?out dir}
J=java/build/bergdb.jar
P=items/028-todo/92-waste-figure/probes
R=items/028-todo/92-waste-figure/runs
mkdir -p "$OUT" "$R"
javac -nowarn -cp $J -d "$OUT" $P/SpaceProbe.java \
    items/028-todo/65-idle-db-space-amplification/probes/Census.java || exit 1
run() {     # file, JVM options, then the probe's arguments
    f=$1; o=$2; shift 2
    # shellcheck disable=SC2086
    java -ea -Xmx3g $o -cp "$OUT:$J" bergdb.core.SpaceProbe "$@" >> "$R/$f.txt" 2>&1
}
rm -f "$R"/*.txt
# No eviction: every replaced value is in memory.
for c in "2000 100 1000 1000000" "20000 100 1000 1000000" "20000 100 1000 50000000" \
        "20000 1000 1000 1000000" "100000 200 100000 1000000" "200000 20 10000 1000000"; do
    run none "" $c 0
done
# Every value taken out of memory after each transaction (Eviction's values schedule):
# estimates, or reads of the size field.
run values "-Devict=values" 20000 100 1000 1000000 0
run values-read "-Devict=values -Dspace.read=true" 20000 100 1000 1000000 0
# A cache budget of 2 MB (the capacity controller).
for c in "100000 200 100000 1000000" "200000 20 10000 1000000"; do
    run budget "" $c 2000000
    run budget-read "-Dspace.read=true" $c 2000000
done
# The same actions on main's jar (MAINJAR, main at 408cd4eb built) and on the prototype's,
# 10 rounds of writes without calls: the stream kept's CRC-32 at each report.
if [ -n "$MAINJAR" ]; then
    for c in "20000 100 1000 1000000 0" "100000 200 100000 1000000 2000000"; do
        # shellcheck disable=SC2086
        java -ea -Xmx3g -Dspace.none=true -Dspace.rounds=10 -cp "$OUT:$MAINJAR" \
            bergdb.core.SpaceProbe $c >> "$R/same-main.txt" 2>&1
        run same-proto "-Dspace.read=true -Dspace.rounds=10" $c
    done
fi
