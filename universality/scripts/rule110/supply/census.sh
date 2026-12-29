#!/bin/zsh
# census.sh OUTDIR TIMEOUT W "B:A B:A ..." [extra args]
# Runs gunsat.py on each (B, A) at window W, one job per core slot (4 at a
# time), nice 12, each killed at TIMEOUT seconds; one log per instance.
OUT=$1; TO=$2; W=$3; LIST=$4; shift 4
PY=/private/tmp/claude-501/s/108434598446/scratchpad/satvenv/bin/python
mkdir -p $OUT
for ba in ${=LIST}; do
  B=${ba%%:*}; A=${ba##*:}
  while [ $(pgrep -f "gunsat.py" | wc -l) -ge 8 ]; do sleep 5; done
  ( nice -n 12 timeout $TO $PY gunsat.py $B $A $W --minper "$@" > $OUT/b${B}a${A}w${W}.txt 2>&1; echo "exit $?" >> $OUT/b${B}a${A}w${W}.txt ) &
  sleep 1
done
wait
