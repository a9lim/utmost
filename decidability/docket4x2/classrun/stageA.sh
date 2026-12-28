#!/bin/bash
# (4, 2) class run, stage A: builds, the (3, 2) table, the plan of (4, 2).
set -euo pipefail
cd ~/Work/utmost
R=target/run42
T="/usr/bin/time -f %e_s_wall_%U_s_user_%M_KB"
stamp() { echo "== $(date +%H:%M:%S) $*"; }
stamp cargo; $T cargo build --release -j 16 2>&1 | tail -2
cd lean
export LEAN_NUM_THREADS=16
stamp lake deps
$T lake build enum Decidability.M4N2.Witness Decidability.M4N2.Special Decidability.M4N2.SpecialLabelled Decidability.M4N2Free Decidability.M4N2FreeMore Decidability.M4N2.Hard.Free5 Decidability.M4N2.Hard.Free6 Decidability.M4N2.Hard.Free7 Decidability.M4N2.Hard.M11 Decidability.M4N2.Hard.M18 Decidability.M4N2.Hard.M32 Decidability.M4N2.Hard.M36 Decidability.M4N2.Hard.M5 Decidability.M4N2.Docket.CounterA Decidability.M4N2.Docket.CounterB Decidability.M4N2.Docket.Zigzag1 Decidability.M4N2.Docket.Zigzag6 Decidability.M4N2.Docket.Zigzag8 2>&1 | grep -v "^✔" | tail -5
cd ..
E=lean/.lake/build/bin/enum
stamp plan 3; $T $E plan 3 threads=16 > $R/plan3.tsv
awk -F"\t" "\$5==\"-\"{print \$4}" $R/plan3.tsv > $R/core3.txt
stamp rank 3 2; $T target/release/utmost rank 3 2 --from $R/core3.txt --threads 16 --certs-out $R/certs3.txt --out $R/missing3.tsv 2>&1 | tail -2
rm -rf lean/Generated/M3N2Core lean/Generated/M3N2Core.lean
stamp emit 3; $T $E emit 3 $R/plan3.tsv lean Generated.M3N2Core certs=$R/certs3.txt holes=$R/holes3.tsv threads=16 2>&1 | tail -2
stamp plan 4; $T $E plan 4 threads=16 > $R/plan4.tsv
cut -f5 $R/plan4.tsv | sort | uniq -c | sort -rn > $R/plan4-kinds.txt
stamp build M3N2Core; (cd lean && $T lake build M3N2Core 2>&1 | grep -v "^✔" | tail -12)
stamp done
