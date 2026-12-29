#!/bin/zsh
# rk.sh TIME [utmost rank args...] : #34 rank over evtc closed set with the run sides of §13
U=../../../../target/release/utmost
M='---1LB_1LC1RD_1RD0LD_1LA0RB'
[[ -n $M28 ]] && M='---1LB_1LC1RD_1RA0LD_1LA0RB'
T=$1; shift
D=$(mktemp -d)
echo '9	9	0,3,2,3,2,3,1,4,1,5,1,6,1,7,1,8,1,6	0,7,2,7,3,7,4,7,5,7,6,7,4,7,1,8,1,8' > $D/sides.txt
python3 ../../evtc.py $M > $D/closed.txt
UTMOST_RANK_SIDES=$D/sides.txt $U rank $M --sweep --threads 1 --time-limit $T --closed @$D/closed.txt "$@" | tail -1
rm -r $D
