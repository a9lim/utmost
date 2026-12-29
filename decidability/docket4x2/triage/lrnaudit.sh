#!/bin/zsh
# lrnaudit.sh: for the machines that rank over utmost's learnt set with both frontiers exempt
# (lrn-both.txt), the same at --max-span 8 and 10, and with one frontier exempt at span 6.
here=${0:A:h}
ms=(---0LB_1RC0LC_1LA0RD_1LB1RD 0LA1LB_0LC---_1LA0RD_1RC0RC 1LA0RB_1LC1RA_0LD---_1LA0LC 1LA0RB_1LC1RA_0LD---_0RA0LC 1LB---_1LC0RD_0LB1LA_1RB0RB)
: > $here/lrn-audit.txt
for m in $ms; do
  (CLOSED=learnt $here/rkd.sh $m lrnB8 --sweep --threads 1 --time-limit 30 --max-span 8 --exempt 'ABCD:.*[0]' --exempt 'ABCD:[0].*' >> $here/lrn-audit.txt) &
  (CLOSED=learnt $here/rkd.sh $m lrnB10 --sweep --threads 1 --time-limit 30 --max-span 10 --exempt 'ABCD:.*[0]' --exempt 'ABCD:[0].*' >> $here/lrn-audit.txt) &
  (CLOSED=learnt $here/rkd.sh $m lrnR --sweep --threads 1 --time-limit 30 --exempt 'ABCD:.*[0]' >> $here/lrn-audit.txt) &
  (CLOSED=learnt $here/rkd.sh $m lrnL --sweep --threads 1 --time-limit 30 --exempt 'ABCD:[0].*' >> $here/lrn-audit.txt) &
  wait
done
echo DONE >> $here/lrn-audit.txt
