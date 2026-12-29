#!/bin/zsh
# rkd.sh SPEC TAG [utmost rank flags...]: rank SPEC over its evtc closed set (sets/SPEC.evtc, made by
# ../evtc.py if missing; utmost's own learnt set when evtc finds nothing, or when CLOSED=learnt) with
# UTMOST_RANK_DUMP; the report and the leftover transitions go to dump/SPEC.TAG.txt.
spec=$1; tag=$2; shift 2
here=${0:A:h}
mkdir -p $here/sets $here/dump
[[ -e "$here/sets/$spec.evtc" ]] || python3 $here/../evtc.py "$spec" > "$here/sets/$spec.evtc"
cl=(--closed "@$here/sets/$spec.evtc")
[[ -s "$here/sets/$spec.evtc" && "$CLOSED" != learnt ]] || cl=()
[[ -n "$CLOSED" && "$CLOSED" != learnt ]] && cl=(--closed "@$CLOSED")
UTMOST_RANK_DUMP=1 "$here/../../../target/release/utmost" rank "$spec" $cl "$@" > "$here/dump/$spec.$tag.txt" 2>&1
echo "$spec $tag: $(grep -E 'rank found|NO RANK|error' "$here/dump/$spec.$tag.txt" | head -2 | tr '\n' ' ')"
