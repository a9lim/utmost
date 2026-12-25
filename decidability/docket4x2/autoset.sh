#!/bin/zsh
# autoset.sh LIST OUT: for each machine of LIST (first column), a closed set
# built from the cyclers of its starts up to span 6 (autocycler.py) and
# completed for the starts up to span 9 (fixset.py). OUT gets the machine and
# the docket options, or FAILED, one line a machine: the input of
# `ladder.py`, which then looks for a rank over that set.
here=${0:A:h}
cut -f1 $1 | while read -r spec; do
  [[ -z $spec || $spec == machine ]] && continue
  base=$(python3 $here/autocycler.py $spec --span 6 2>/dev/null)
  fixed=$(timeout 300 python3 $here/fixset.py $spec --span 9 -- ${=base})
  print -r -- "$spec	$fixed" >> $2
done
