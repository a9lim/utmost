#!/bin/bash
# (4, 2) class run, stage D: a later emission, with the witnesses found since
# the first (rank at 30 s, the walk at larger K, the ranked walk's, the
# extent family's, the run classes', ExtentLex's and the LP
# weights' theorems), at the cuts of the first, so that only the
# chunks whose rows change are written again. The new files are cut down to
# the holes' orbits (stageD-filter), so that no table that passed already
# moves to a cheaper witness and rewrites its chunk. The families' own
# modules are built first, apart from the chunks: one extent part peaks at
# 32 GB, and goes alone after the others. Then stageC.sh builds what changed.
set -euo pipefail
cd ~/Work/utmost
R=target/run42
T="/usr/bin/time -f %e_s_wall_%U_s_user_%M_KB"
E=lean/.lake/build/bin/enum
U=target/release/utmost
B=${B:-12}
CERTS=${CERTS:-$R/certs4.txt,$R/certs-docket.txt,$R/certs30.txt,$R/certs30b.txt,$R/certs180.txt}
stamp() { echo "== $(date +%H:%M:%S) $*"; }
stamp tool; (cd lean && $T lake build enum 2>&1 | tail -1)
stamp families
python3 decidability/docket4x2/walkwcert.py --emit decidability/data/4x2-walkw-pass.tsv lean
python3 decidability/docket4x2/extcert.py --emit decidability/data/4x2-extent-pass.tsv lean
python3 decidability/docket4x2/runcert.py --emit decidability/data/4x2-run-pass.tsv lean
python3 decidability/docket4x2/lexcert.py --emit decidability/data/4x2-lex-pass.tsv lean
python3 decidability/docket4x2/lpcert.py --emit decidability/data/4x2-lp-pass.tsv lean
# The heaviest extent part (32 GB) alone, after the others.
heavy=$(ls -S lean/Generated/Extent/Part*.lean | head -1 | xargs basename -s .lean)
mods=$(ls lean/Generated/Extent/Part*.lean | xargs -n1 basename -s .lean | grep -vx "$heavy" | sed 's/^/+Generated.Extent./')
(cd lean && LEAN_NUM_THREADS=$B $T lake build WalkWBatch ExtentRunBatch ExtentLexBatch ExtentLPBatch $mods 2>&1 | grep -v "^✔" | tail -5)
echo "heavy part $heavy"
(cd lean && LEAN_NUM_THREADS=2 $T lake build ExtentBatch 2>&1 | grep -v "^✔" | tail -5)
cat $R/walk4.tsv $R/walkK-holes.tsv $R/walkV.tsv > $R/walk4b.tsv
W="certs=$CERTS trail=$R/trail4.tsv walk=$R/walk4b.tsv"
P="decidability/data/4x2-proved.tsv,$R/walkw-proved-holes.tsv,$R/extent-proved-holes.tsv,$R/run-proved-holes.tsv,$R/lex-proved-holes.tsv,$R/lp-proved-holes.tsv"
O="weight=150000 group=100 threads=48 cuts=$R/cuts.tsv"
stamp emit pre; rm -rf $R/pre && mkdir -p $R/pre
$T $E emit 4 $R/plan4.tsv $R/pre Generated.M4N2Core $W proved=$P $O holes=$R/holes-pre2.tsv heavy-out=$R/heavy2.txt 2>&1 | tail -2
wc -l < $R/heavy2.txt
stamp split
$T $U rank 4 2 --certs $R/heavy2.txt --split-out $R/heavy-proved2.tsv --lean Generated.M4N2Heavy --lean-root lean 2>&1 | tail -1
stamp emit; touch $R/emit.stamp
$T $E emit 4 $R/plan4.tsv lean Generated.M4N2Core $W proved=$P,$R/heavy-proved2.tsv $O holes=$R/holes2.tsv 2>&1 | tail -2
cut -f3 $R/holes2.tsv | sort | uniq -c
echo "chunk files written: $(find lean/Generated/M4N2Core -newer $R/emit.stamp -name '*.lean' | wc -l)"
stamp done
