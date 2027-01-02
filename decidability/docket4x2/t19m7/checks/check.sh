#!/usr/bin/env bash
# Recompute small cases and compare the independent large-run logs.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for script in doubled doubled7 check_joint check_zeck check_down check_depth \
    check_lap check_all check_gap check_band check_fraction \
    pattern_obstruction run_obstruction; do
    printf '\n== %s.py ==\n' "$script"
    python3 "$script.py"
done
