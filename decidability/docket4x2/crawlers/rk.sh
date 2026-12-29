#!/bin/zsh
# rk.sh SPEC LEFT RIGHT TIME [flags]: rank SPEC over its evtc closed set (../triage/sets/SPEC.evtc)
# times the side automata sides.py LEFT RIGHT, --sweep, one thread, with UTMOST_RANK_DUMP into
# dump/SPEC.LEFT.RIGHT.txt; prints one summary line. CLOSED=file overrides the closed set.
spec=$1; l=$2; r=$3; t=$4; shift 4
here=${0:A:h}
mkdir -p $here/dump $here/tmp
cl=$here/../triage/sets/$spec.evtc
[[ -n "$CLOSED" ]] && cl=$CLOSED
sf=$here/tmp/$spec.$l.$r.sides
python3 $here/sides.py $l $r > $sf
out=$here/dump/$spec.$l.$r${TAG:+.$TAG}.txt
UTMOST_RANK_SIDES=$sf UTMOST_RANK_DUMP=1 "$here/../../../target/release/utmost" rank "$spec" --closed "@$cl" --sweep --threads 1 --time-limit $t "$@" > $out 2>&1
echo "$spec $l/$r${TAG:+ $TAG}: $(grep -E '^machine=' $out | sed 's/.*side_states=\([0-9x]*\).*transitions=\([0-9]*\)/\1 tr=\2/') $(grep -E 'rank found|class transitions are left|error' $out | head -2 | tr '\n' ' ' | cut -c1-150)"
