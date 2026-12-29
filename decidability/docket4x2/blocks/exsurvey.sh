#!/bin/zsh
U=${UTMOST:-target/release/utmost}
for m in ---0LB_1RC0LC_1RD1LD_1LA0RB 0LB---_1RC0LC_0RD0RA_1LA1RB 1LB---_1RC0LB_1LD0RB_1LA0LC 1LB---_1RC0RB_1LD1LC_1RB0LA; do
 for q in A B C D; do for s in 0 1; do
  r=$(nice -n 12 $U rank $m --sweep --exempt "$q:.*[$s].*" --time-limit 20 2>&1 | grep -E "rank found|NO RANK|error" | head -1)
  echo "$m $q$s ${r[1,90]}"
 done; done
done
