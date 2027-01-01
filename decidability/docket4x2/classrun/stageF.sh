#!/bin/bash
# (4, 2) class run, stage F (2027-01-01): the third fold-in, of the holes the
# kernel-checked batches closed since the second (docs/STATUS.md, "Holes
# closed since the last fold-in"). As in stage D, the emission is at the cuts
# of the run, so only the chunks whose rows change are written again.
#
# - The batches' theorems go in through one proved file (foldin.py): the rows
#   of their `decidability/data/4x2-*-proved.tsv` on hole tables, one per
#   machine.
# - The emitted families those rows use, other than Refine, are copied into
#   lean/Generated from a checkout that built them before this runs (the Mac
#   on 2027-01-01). Refine is emitted here from its checked-in certificates.
# - Since e59f11b only the `Utmost` umbrella changed under the chunks (four
#   new imports), so the chunks that import `Decidability.M4N2.Special` or
#   `M4N2Free` rebuild too, about 25; `Enum.lean`, `Witness`, `ByCore` and
#   `Holes`, the toolchain and the package options are as the run left them.
# - Meant to run beside other work under a memory cap (a systemd unit with
#   MemoryMax): B threads, 12 by default. A chunk the cap ends fails alone;
#   the build is tried again at smaller widths.
set -euo pipefail
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
cd ~/Work/utmost
R=target/run42
T="/usr/bin/time -f %e_s_wall_%U_s_user_%M_KB"
E=lean/.lake/build/bin/enum
B=${B:-12}
export LEAN_NUM_THREADS=$B
CERTS=$R/certs4.txt,$R/certs-docket.txt,$R/certs30.txt,$R/certs30b.txt,$R/certs180.txt
stamp() { echo "== $(date +%H:%M:%S) $*"; }

stamp tools
cargo build --release 2>&1 | tail -1
(cd lean && $T lake build enum 2>&1 | tail -1)

stamp refine
python3 decidability/docket4x2/refine.py --emit decidability/data/4x2-refine-certs.txt \
  decidability/data/4x2-refine-proved.tsv lean
git status --short -- decidability/data lean/*.lean

stamp proved
python3 decidability/docket4x2/classrun/foldin.py decidability/data/4x2-holes.tsv \
  $R/foldin-proved.tsv $R/foldin-mods.txt
mods=$(sed 's/^/+/' $R/foldin-mods.txt | tr '\n' ' ')

# The emitted families take some 3 GB a module, so 12 at once outgrew a 35 GB
# cap on the first try (2026-12-31 21:43, one lean ended by the kernel); FB,
# 6 by default, then narrower. Lake keeps what finished.
ok=0
for w in ${FB:-6} 3 1; do
  stamp "families at width $w"
  if (cd lean && LEAN_NUM_THREADS=$w $T lake build $mods > ../$R/familiesF-$w.log 2>&1); then
    tail -2 $R/familiesF-$w.log; ok=1; break
  fi
  grep -v "^✔" $R/familiesF-$w.log | grep -E "error|✖" | head -5 || true
done
[ $ok = 1 ] || { stamp "families failed"; exit 1; }

W="certs=$CERTS trail=$R/trail4.tsv walk=$R/walk4b.tsv"
P="decidability/data/4x2-proved.tsv,$R/walkw-proved-holes.tsv,$R/extent-proved-holes.tsv,$R/run-proved-holes.tsv,$R/lex-proved-holes.tsv,$R/lp-proved-holes.tsv,$R/foldin-proved.tsv"
O="weight=150000 group=100 threads=$B cuts=$R/cuts.tsv"

stamp emit pre
rm -rf $R/pre4 && mkdir -p $R/pre4
$T $E emit 4 $R/plan4.tsv $R/pre4 Generated.M4N2Core $W proved=$P $O \
  holes=$R/holes-pre4.tsv heavy-out=$R/heavy4.txt 2>&1 | tail -2
if cmp -s <(sort $R/heavy4.txt) <(sort $R/heavy2.txt); then
  echo "heavy certificates as in stage D: keeping Generated.M4N2Heavy"
  HP=$R/heavy-proved2.tsv
else
  echo "heavy certificates changed: $(wc -l < $R/heavy4.txt) now"
  target/release/utmost rank 4 2 --certs $R/heavy4.txt --split-out $R/heavy-proved4.tsv \
    --lean Generated.M4N2Heavy --lean-root lean 2>&1 | tail -1
  HP=$R/heavy-proved4.tsv
fi

stamp emit
touch $R/emit4.stamp
$T $E emit 4 $R/plan4.tsv lean Generated.M4N2Core $W proved=$P,$HP $O \
  holes=$R/holes4.tsv 2>&1 | tail -2
echo "holes left: $(grep -vc '^#' $R/holes4.tsv)"
echo "chunk files written: $(find lean/Generated/M4N2Core -newer $R/emit4.stamp -name '*.lean' | wc -l)"

ok=0
for w in $B $((B / 2)) 3; do
  stamp "build at width $w"
  if (cd lean && LEAN_NUM_THREADS=$w $T lake build M4N2Core M4N2Holes > ../$R/buildF-$w.log 2>&1); then
    tail -2 $R/buildF-$w.log; ok=1; break
  fi
  grep -v "^✔" $R/buildF-$w.log | grep -E "error|✖" | head -5 || true
done
[ $ok = 1 ] || { stamp "build failed"; exit 1; }

stamp axioms
(cd lean && $T lake env lean ../$R/axioms.lean) 2>&1 | tail -20
stamp done
