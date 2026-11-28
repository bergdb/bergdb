#!/bin/sh
# bergdb 028-65: the sweep of ../runs/, from the repository's root, after java/build.sh.
# JAR is the jar to run on: java/build/bergdb.jar for main, or one built with 028-75's
# prototype.diff applied (its switches after JAR: -Dproto.x=true -Dproto.knum=4 -Dproto.m=true
# for (c1) with M2' and k = 2; -Dproto.off=true for main's rule, with M.exact). OUT is a
# directory for the classes. PART is idle (IdleShapeProbe's grid), live (LiveProbe's), or both.
# Usage: sh items/028-todo/65-idle-db-space-amplification/probes/sweep.sh OUT JAR PART [switches]
# Kind: functional (bytes only).
OUT=${1:?out dir}
J=${2:?jar}
PART=${3:?idle, live or both}
shift 3
P=items/028-todo/65-idle-db-space-amplification/probes
mkdir -p "$OUT"
javac -nowarn -cp "$J" -d "$OUT" $P/*.java || exit 1
if [ "$PART" = idle ] || [ "$PART" = both ]; then
    for ns in 30 14 8; do
    for sd in 50000000 1000000 10000; do
    for n in 300 3000 30000; do
    for segs in 2 12 30; do
    for val in 0 100 1000; do
    for rounds in 20 5; do
        java "$@" -Dns=$ns -ea -Xmx4g -cp "$OUT:$J" bergdb.core.IdleShapeProbe $n $segs $val $sd $rounds \
            || echo "FAILED IdleShapeProbe ns $ns $n $segs $val $sd $rounds"
    done; done; done; done; done; done
fi
if [ "$PART" = live ] || [ "$PART" = both ]; then
    for ns in 30 8; do
    for sd in 50000000 1000000 100000; do
    for c in "2000 100" "20000 20" "20000 100" "20000 1000" "200000 20" "200000 100" "100000 1000"; do
        echo "== LiveProbe $c 1000 $sd ns $ns"
        java "$@" -Dns=$ns -ea -Xmx4g -cp "$OUT:$J" bergdb.core.LiveProbe $c 1000 $sd \
            || echo "FAILED LiveProbe ns $ns $c $sd"
    done; done; done
fi
