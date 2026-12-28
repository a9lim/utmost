#!/bin/bash
# (4, 2) class run, stage E: after the chunk build (stageC.sh) ends, build
# what it left, the chunks the memory guard ended and what depends on them,
# at a smaller width, up to three times; then the axioms of the theorem.
cd ~/Work/utmost
R=target/run42
T="/usr/bin/time -f %e_s_wall_%U_s_user_%M_KB"
stamp() { echo "== $(date +%H:%M:%S) $*"; }
while pgrep -f "lake build M4N2Core" > /dev/null; do sleep 20; done
stamp stage C ended
for i in 1 2 3; do
  stamp "build $i"
  (sleep 30; exec $R/memguard.sh) >> $R/memguard.log 2>&1 &
  if (cd lean && LEAN_NUM_THREADS=${B:-8} $T lake build M4N2Core M4N2Holes > ../$R/buildE$i.log 2>&1); then
    tail -1 $R/buildE$i.log; stamp built; break
  fi
  tail -1 $R/buildE$i.log; grep -c "error" $R/buildE$i.log
done
stamp axioms
(cd lean && $T lake env lean ../$R/axioms.lean) > $R/axioms.log 2>&1
cat $R/axioms.log
stamp done
