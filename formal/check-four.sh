#!/usr/bin/env bash
# From formal/ after lake build FourAudit.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -IB -u check_rows.py 2>&1 | tee logs/four-rows.txt
python3 -B -u check_four.py 2>&1 | tee logs/four-controls.txt
leanchecker -v --fresh FourBound 2>&1 | tee logs/four-kernel.txt
grep -Fxq 'replaying FourBound with --fresh' logs/four-kernel.txt
echo 'Kernel replay passed for the four-clique proofs and their imports.'
