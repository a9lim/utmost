#!/bin/zsh
# ladder.sh OUT TIMEOUT W "B:A ..." : sequential gunsat runs (nice 12), one
# summary line per instance in OUT
PY=/private/tmp/claude-501/s/108434598446/scratchpad/satvenv/bin/python
OUT=$1; TO=$2; W=$3; LIST=$4; shift 4
for ba in ${=LIST}; do
  B=${ba%%:*}; A=${ba##*:}
  r=$(nice -n 12 timeout $TO $PY gunsat.py $B $A $W "$@" 2>&1 | grep -E "^B |status|gap classes|output objects" | tr '\n' ' ')
  echo "b=$B a=$A W=$W :: ${r:-timeout $TO}" >> $OUT
done
