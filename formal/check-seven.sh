#!/usr/bin/env bash
# Run in formal/. The default builds the three imported roots from this checkout.
set -euo pipefail
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p logs
lean --version | grep -F 'version 4.36.0'
if [[ $# -eq 0 ]]; then
  lake build TriangleSign FourScore FourTypical 2>&1 | tee logs/seven-imports.txt
  deps="$(lake env printenv LEAN_PATH)"
elif [[ $# -eq 1 && "$1" == "--prebuilt" ]]; then
  deps="${LEAN_PATH:?Set LEAN_PATH to the prebuilt imports}"
else
  echo 'usage: bash check-seven.sh [--prebuilt]' >&2
  exit 2
fi
test -n "$deps"
deps="$(python3 -IB -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$deps")"
if [[ "$(uname -s)" == Darwin ]] && command -v xcrun >/dev/null; then
  headers="$(xcrun --show-sdk-path)/usr/include/c++/v1"
  if [[ -f "$headers/algorithm" ]]; then
    export CPLUS_INCLUDE_PATH="$headers${CPLUS_INCLUDE_PATH:+:$CPLUS_INCLUDE_PATH}"
  fi
fi
out="$PWD/logs"
work="$(mktemp -d "$PWD/.seven.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
cp Seven*.lean check_seven.py "$work/"
python3 -IB seven_input.py --output "$work/SevenInput.lean"
python3 -IB seven_input.py --check --output "$work/SevenInput.lean"
python3 -IB seven_readback.py "$work" 2>&1 | tee "$out/seven-readback.txt"
python3 -B -u seven_finite.py 2>&1 | tee "$out/seven-finite.txt"
export LEAN_PATH="$work:$deps"
cd "$work"
: > "$out/seven-build.txt"
for module in SevenWords SevenExclusions SevenAverage SevenPatterns SevenBlocks \
              SevenTriangle SevenFour SevenLimit SevenFinal SevenData SevenInteger \
              SevenLDL SevenInput SevenTheorem SevenDistinct SevenMeans SevenGraph; do
  echo "Building $module" | tee -a "$out/seven-build.txt"
  lean -j1 -s65536 -DwarningAsError=true -o "$module.olean" "$module.lean" \
      2>&1 | tee -a "$out/seven-build.txt"
done
python3 -IB -u check_seven.py 2>&1 | tee "$out/seven-controls.txt"
leanchecker -v --fresh SevenGraph 2>&1 | tee "$out/seven-kernel.txt"
grep -Fxq 'replaying SevenGraph with --fresh' "$out/seven-kernel.txt"
echo 'Section 5 checks and fresh replay passed.'
