#!/bin/zsh
# mkclosed.sh OUTDIR: the glider closed sets of 4x2-gliders.md sections 2-3, written as
# OUTDIR/m6-glide.txt (evtc's 2 patterns, M6's j family: literal j = 2..18, starred j = 60)
# and OUTDIR/m7-glide.txt (M7's j family: literal j = 1..17, starred j = 61).
# Each passes `utmost rank SPEC --closed @FILE`'s exact check. M6's a >= 2 gliders
# (section 5) are not in m6-glide.txt.
here=${0:A:h}; out=$1; mkdir -p "$out"
M6=---1LB_1LA0LC_1RD0LC_0RC0LA; M7=---1LB_1LA1RC_1RD0LC_0RC0LA
s6() { python3 -c "import sys; j=int(sys.argv[1]); print('C:[0]00000111011101' + '1'*(j-1) + '0110' + '10'*30)" $1; }
s7() { python3 -c "import sys; j=int(sys.argv[1]); print('C:[0]0001111011101' + '1'*(j-1) + '010' + '0'*30)" $1; }
{ cat $here/m6-evtc.txt
  python3 $here/gpat.py $M6 0 2 $(for j in $(seq 2 2 18); do s6 $j; done)
  BLOCKS='10:5:1,1:8:2,0:8:2' python3 $here/gpat.py $M6 0 2 $(s6 60); } | awk '!s[$0]++' > $out/m6-glide.txt
{ cat $here/m7-evtc.txt
  python3 $here/gpat.py $M7 0 2 $(for j in $(seq 1 2 17); do s7 $j; done)
  BLOCKS='10:5:1,1:8:2,0:8:2' python3 $here/gpat.py $M7 0 2 $(s7 61); } | awk '!s[$0]++' > $out/m7-glide.txt
wc -l $out/m6-glide.txt $out/m7-glide.txt
