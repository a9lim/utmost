#!/bin/bash
# (4, 2) class run, stage B: witnesses for the core, the emission, the build.
# Runs at nice 19 beside other jobs; J processes or threads at a time.
set -euo pipefail
cd ~/Work/utmost
R=target/run42
J=${J:-16}
B=${B:-12}
T="/usr/bin/time -f %e_s_wall_%U_s_user_%M_KB"
E=lean/.lake/build/bin/enum
U=target/release/utmost
P=decidability/docket4x2/enumcerts.py
stamp() { echo "== $(date +%H:%M:%S) $*"; }
stamp tool; (cd lean && $T lake build enum 2>&1 | tail -1); $T cargo build --release 2>&1 | tail -1
python3 $R/lists.py core $R/plan4.tsv $R/core4.tsv
wc -l < $R/core4.tsv
cut -f2 $R/core4.tsv > $R/core4-specs.txt
stamp trail; rm -rf $R/trail-parts && mkdir -p $R/trail-parts
split -n l/$J -d $R/core4-specs.txt $R/trail-parts/in.
for f in $R/trail-parts/in.*; do
  python3 $P trail $f > ${f/in./out.} 2> ${f/in./err.} &
done
wait
cat $R/trail-parts/out.* > $R/trail4.tsv; wc -l < $R/trail4.tsv
stamp walk; $T python3 $P walk decidability/data/4x2-walk-pass.tsv,decidability/data/4x2-walkref-pass.tsv > $R/walk4.tsv; wc -l < $R/walk4.tsv
python3 $R/lists.py rest $R/core4.tsv $R/trail4.tsv $R/uncert-keys.txt $R/rank-in.txt
stamp rank; $T $U rank 4 2 --from $R/rank-in.txt --time-limit 5 --threads $J --certs-out $R/certs4.txt --out $R/missing4.tsv 2>&1 | tail -2
gunzip -c decidability/data/4x2-certs-docket.txt.gz > $R/certs-docket.txt
W="certs=$R/certs4.txt,$R/certs-docket.txt trail=$R/trail4.tsv walk=$R/walk4.tsv"
O="weight=150000 group=100 threads=$J"
stamp emit 1; rm -rf $R/pre && mkdir -p $R/pre
$T $E emit 4 $R/plan4.tsv $R/pre Generated.M4N2Core $W proved=decidability/data/4x2-proved.tsv \
  $O holes=$R/holes-pre.tsv heavy-out=$R/heavy.txt 2>&1 | tail -2
wc -l < $R/heavy.txt
stamp split; rm -rf lean/Generated/M4N2Heavy
if [ -s $R/heavy.txt ]; then
  $T $U rank 4 2 --certs $R/heavy.txt --split-out $R/heavy-proved.tsv --lean Generated.M4N2Heavy --lean-root lean 2>&1 | tail -2
else
  : > $R/heavy-proved.tsv
fi
stamp emit 2; rm -rf lean/Generated/M4N2Core lean/Generated/M4N2Core.lean
$T $E emit 4 $R/plan4.tsv lean Generated.M4N2Core $W proved=decidability/data/4x2-proved.tsv,$R/heavy-proved.tsv \
  $O holes=$R/holes.tsv cuts-out=$R/cuts.tsv 2>&1 | tail -2
cut -f3 $R/holes.tsv | sort | uniq -c
stamp done
