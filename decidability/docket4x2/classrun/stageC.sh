#!/bin/bash
# (4, 2) class run, stage C: the kernel's checks of every chunk, and the theorems.
set -uo pipefail
cd ~/Work/utmost/lean
R=../target/run42
export LEAN_NUM_THREADS=${B:-12}
T="/usr/bin/time -f %e_s_wall_%U_s_user_%S_s_sys_%M_KB"
stamp() { echo "== $(date +%H:%M:%S) $*"; }
TARGETS="M4N2Core M4N2Holes"
[ -f Generated/M4N2Core/Closed.lean ] && TARGETS="$TARGETS M4N2Class"
stamp build $TARGETS
$T lake build $TARGETS > $R/build.log 2>&1
echo "exit $?"
grep -v "^✔" $R/build.log | grep -v "^⚠\\|^ℹ" | tail -40
stamp done
