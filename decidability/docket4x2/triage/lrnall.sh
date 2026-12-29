#!/bin/zsh
# lrnall.sh: utmost's learnt closed set (not evtc) with both frontiers exempt, --sweep, 30 s, over the
# machines whose evtc sets left leftovers; two at a time. One line each to lrn-both.txt.
here=${0:A:h}
ms=(---0LB_1LC1RD_1LA1LD_1RB0RB ---0LB_1RC0LC_1LA0RD_1LB1RD ---0LB_1RC0LD_1LA0RB_1RD0LC ---0LB_1RC1RD_0RC1RB_1LA0LD ---1LB_1RC1LD_1RD0RB_0LA0LB 0LA1LB_0LC---_1LA0RD_1RC0RC 0LB---_0LC0RC_0RD1LA_1RB0RB 0LB---_0LC0RC_0RD1LA_1RB0RD 1LA0LB_0LC---_0RA1RD_1LD0RC 1LA0LB_0LC---_0RD0RA_1RC0RC 1LA0RB_1LC1RA_0LD---_0RA0LC 1LA0RB_1LC1RA_0LD---_1LA0LC 1LB---_1LC0RD_0LB1LA_1RB0RB 1LB---_1RC1LD_0RD0RC_1LA0LB)
: > $here/lrn-both.txt
for ((i=1; i<=${#ms}; i+=2)); do
  for m in $ms[$i] $ms[$((i+1))]; do
    [[ -n $m ]] && (CLOSED=learnt $here/rkd.sh $m lrnB --sweep --threads 1 --time-limit 30 --exempt 'ABCD:.*[0]' --exempt 'ABCD:[0].*' >> $here/lrn-both.txt) &
  done
  wait
done
echo DONE >> $here/lrn-both.txt
