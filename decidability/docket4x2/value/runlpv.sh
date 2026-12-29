#!/bin/zsh
# lpv.py over the targets: FAMS, K and sim given; one line per run
out=$1; shift
while read m s; do
  for fam in ${=FAMS}; do for K in ${=KS}; do for sim in $( [ -n "$SIMK" ] && echo $K || echo 0 $K ); do
    r=$(timeout ${TO:-200} python3 lpv.py $m $s $K $sim $fam 2>&1 | tail -3 | tr '\n' ' ')
    print -r -- "$m	$s	$fam	K=$K	sim=$sim	$r" >> $out
  done; done; done
done < targets.txt
