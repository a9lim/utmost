#!/bin/bash
# (4, 2) class run, stage D: the second emission, with the witnesses found
# since the first (rank at 30 s, the walk at larger K, the ranked walk's
# theorems), at the cuts of the first, so that only the chunks whose rows
# change are written again; then the build of what changed.
set -euo pipefail
cd ~/Work/utmost
R=target/run42
J=${J:-16}
T="/usr/bin/time -f %e_s_wall_%U_s_user_%M_KB"
E=lean/.lake/build/bin/enum
U=target/release/utmost
stamp() { echo "== $(date +%H:%M:%S) $*"; }
stamp tool; (cd lean && $T lake build enum 2>&1 | tail -1)
stamp walkw; python3 decidability/docket4x2/walkwcert.py --emit decidability/data/4x2-walkw-pass.tsv lean
cat $R/walk4.tsv $R/walkK.tsv > $R/walk4b.tsv
C="$R/certs4.txt,$R/certs-docket.txt,$R/certs30.txt,$R/certs30b.txt"
W="certs=$C trail=$R/trail4.tsv walk=$R/walk4b.tsv"
P="decidability/data/4x2-proved.tsv,decidability/data/4x2-walkw-proved.tsv"
O="weight=150000 group=100 threads=48 cuts=$R/cuts.tsv"
stamp emit pre; rm -rf $R/pre && mkdir -p $R/pre
$T $E emit 4 $R/plan4.tsv $R/pre Generated.M4N2Core $W proved=$P $O holes=$R/holes-pre2.tsv heavy-out=$R/heavy2.txt 2>&1 | tail -1
wc -l < $R/heavy2.txt
stamp split
$T $U rank 4 2 --certs $R/heavy2.txt --split-out $R/heavy-proved2.tsv --lean Generated.M4N2Heavy --lean-root lean 2>&1 | tail -1
stamp emit
$T $E emit 4 $R/plan4.tsv lean Generated.M4N2Core $W proved=$P,$R/heavy-proved2.tsv $O holes=$R/holes2.tsv 2>&1 | tail -1
cut -f3 $R/holes2.tsv | sort | uniq -c
stamp done
