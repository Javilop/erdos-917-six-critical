#!/usr/bin/env bash
# Run in formal/. The default builds both prerequisites from this checkout.
set -euo pipefail
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1
mkdir -p logs
lean --version | grep -F 'version 4.36.0'
if [[ $# -eq 0 ]]; then
  lake build TriangleSign FourBound 2>&1 | tee logs/sign-imports.txt
  deps="$(lake env printenv LEAN_PATH)"
elif [[ $# -eq 1 && "$1" == "--prebuilt" ]]; then
  deps="${LEAN_PATH:?Set LEAN_PATH to the prebuilt imports}"
else
  echo 'usage: bash check-sign.sh [--prebuilt]' >&2
  exit 2
fi
test -n "$deps"
deps="$(python3 -IB -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$deps")"
out="$PWD/logs"
work="$(mktemp -d "$PWD/.sign.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
cp Sign*.lean Seven*.lean check_sign.py "$work/"
export LEAN_PATH="$work:$deps"
{
  python3 -IB check_rows.py
  python3 -IB emit_sign.py --check --output "$work/SignData.lean"
  python3 -IB seven_input.py --output "$work/SevenInput.lean"
  python3 -IB seven_input.py --check --output "$work/SevenInput.lean"
  python3 -IB seven_readback.py "$work"
} 2>&1 | tee "$out/sign-data.txt"
cd "$work"
: > "$out/sign-build.txt"
for module in SevenWords SevenExclusions SevenAverage SevenPatterns SevenBlocks \
              SevenTriangle SevenFour SevenLimit SevenFinal SevenData SevenInteger \
              SevenLDL SevenInput SevenTheorem SevenDistinct SevenMeans SevenGraph \
              SignKernel SignData SignLanes SignAtoms SignPadding SignCells SignMatrix \
              SignSums SignScalar SignSemantic SignRadix SignHeaders SignCoverage SignCatalogue \
              SignTableB SignTableC SignPassB SignPassC SignSound SignBound SignGraph SignTests; do
  echo "Building $module" | tee -a "$out/sign-build.txt"
  lean -j1 -s65536 -DwarningAsError=true -o "$module.olean" "$module.lean" \
      2>&1 | tee -a "$out/sign-build.txt"
done
python3 -IB -u check_sign.py 2>&1 | tee "$out/sign-controls.txt"
leanchecker -v --fresh SignGraph 2>&1 | tee "$out/sign-kernel.txt"
grep -Fxq 'replaying SignGraph with --fresh' "$out/sign-kernel.txt"
echo 'Group sign proofs, two-premise graph reductions and fresh replay passed.'
