#!/bin/bash
# oldone.sh MACHINE SECONDS: the rank search of e20d855 on one machine; its
# certificate, if any, appended to oldrank-certs.txt, and a line to oldrank-log.tsv.
D=$HOME/scratch/utmost-old
M=$1; T=$2
mkdir -p $D/one
echo "$M" > $D/one/$M.in
S=$(date +%s)
R=$(nice -n 12 $D/target/release/utmost rank 4 2 --from $D/one/$M.in --certs-out $D/one/$M.cert --threads 1 --time-limit $T 2>&1)
E=$(( $(date +%s) - S ))
if [ -s $D/one/$M.cert ]; then
  flock $D/oldrank-certs.txt sh -c "cat $D/one/$M.cert >> $D/oldrank-certs.txt"
  V=OK
elif echo "$R" | grep -q "cut off by the time limit, counted in the two lines around this one: 1"; then
  V=timeout
else
  V=NO
fi
flock $D/oldrank-log.tsv sh -c "printf '%s\t%s\t%s\t%s\n' $M $V $T $E >> $D/oldrank-log.tsv"
