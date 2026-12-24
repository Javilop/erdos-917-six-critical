#!/usr/bin/env bash
# Run from the directory containing TriangleBound.lean after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify.py 2>&1 | tee logs/controls.txt
leanchecker -v --fresh TriangleBound 2>&1 | tee logs/kernel.txt
grep -Fxq 'replaying TriangleBound with --fresh' logs/kernel.txt
echo 'Kernel replay passed for the triangle theorem and its imports.'
