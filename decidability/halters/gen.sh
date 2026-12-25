#!/bin/zsh
# gen.sh NAME SPEC CAP LMAX  -> data/NAME_L{L}.txt
name=$1; spec=$2; cap=$3; lmax=$4
for L in $(seq 1 $lmax); do
  ./brute "$spec" $L $cap > data/${name}_L${L}.txt &
done
wait
