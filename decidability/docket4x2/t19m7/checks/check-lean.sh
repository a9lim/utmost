#!/usr/bin/env bash
# Build the proof tree independently of the generated (4, 2) class tables.
set -euo pipefail
cd "$(dirname "$0")/../../../../lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake --wfail build Decidability.M4N2.Gliders.T19M7
