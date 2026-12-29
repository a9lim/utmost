#!/bin/bash
# fscreen: distinct rows/cols of the remaining-visit count at L = 6, 8, 10, 11 for one machine
m=$1; side=$2
out="$m $side"
for L in 6 8 10 11; do
  r=$(./ftab2 "$m" "evtc_all/$m.txt" $side $L $L 20000 | sed 's/LU [0-9]* LV [0-9]*: //')
  out="$out | L$L $r"
done
echo "$out"
