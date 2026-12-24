#!/usr/bin/env python3
"""Exercise the failure paths. Run with python3 -IB checks/controls.py."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parent
verifier = runpy.run_path(str(root / "check.py"))
proof = json.loads((root / "proof.json").read_text())
count = 0

def reject(message, function, arg):
    global count
    with redirect_stdout(StringIO()):
        try:
            verifier[function](arg)
        except ValueError as exc:
            if str(exc) != message:
                raise
            count += 1
            return
    raise RuntimeError(f"Undetected change, expected {message!r}")

verifier["positive"]([[4, -5], [-5, 7]])
for m in ([[1, 2], [2, 1]], [[2, -2], [-2, 2]], [[-1]], [[1, 0], [0, 0]]):
    reject("positive leading minors", "positive", m)
reject("symmetry", "positive", [[2, 1], [0, 2]])
reject("integral entries", "positive", [[2.0]])
reject("nonnegative multipliers", "scalar", [["C", 1, -1]])
reject("four-clique parameters", "scalar", [["B", 0, 1]])
reject("triangle parameters", "scalar", [["T", 1, 1]])
r, mask, lookup, q = proof["blocks"][0]
reject("flag index", "blocks", [[r, mask, [len(q)+1]+lookup[1:], q]])
reject("lookup length", "blocks", [[r, mask, lookup[:-1], q]])
reject("root mask", "blocks", [[r, -1, lookup, q]])
reject("positive scale", "verify", {**proof, "scale": 0})
reject("certificate inequality", "verify", {**proof, "scale": 1000*proof["scale"]})
print(count, "invalid tests rejected on the intended checks")
