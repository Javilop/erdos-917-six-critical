#!/usr/bin/env python3
"""Check all sign axiom reports and require type errors on the altered proof lines."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = """SignKernel SignData SignLanes SignAtoms SignPadding SignCells SignMatrix SignSums
SignScalar SignSemantic SignRadix SignHeaders SignCoverage SignCatalogue SignTableB SignTableC
SignPassB
SignPassC SignSound SignBound SignGraph SignTests""".split()
CHANGES = [
    ("tableB", "fee matrixB", "fee matrixC"),
    ("tableB", "8192 +", "8191 +"),
    ("tableC", "fee matrixC", "fee matrixB"),
    ("tableC", "+ amount .C (contents inventory j)", "- amount .C (contents inventory j)"),
    ("threshold", "81 *", "82 *"),
    ("threshold", "scalar d m p q i j", "scalar d m q p i j"),
    ("encoding", "i < 1296", "i < 1295"),
    ("encoding", "pad A p", "pad A (p+1)"),
    ("completion", "q < 16", "q < 15"),
    ("completion", "flag q k = true", "flag q k = false"),
    ("gainSum", "A.bill B r", "B.bill A r"),
    ("gainSum", "gain r x", "fun y => gain r y x"),
    ("finite", "A.L ⊆ A.S", "A.L ⊆ A.T"),
    ("finite", "A.idx k ≠ k", "A.idx k = k"),
    ("finite", "A.extra i ≤ A.contacts i", "A.extra i ≤ A.contacts i + 1"),
    ("finite", "0 ≤", "0 <"),
    ("finite", "+ B.bill A r", "- B.bill A r"),
    ("actual", "270480", "270479"),
    ("actual", "90990", "90989"),
    ("actual", "r.b z w", "r.full z w"),
    ("actual", "- (r.u", "+ (r.u"),
    ("raw", "r.full", "r.b"),
    ("raw", "¬adj z", "adj z"),
    ("raw", "if adj z w", "if adj z z"),
    ("raw", "S z ∩ S w", "S z ∪ S w"),
    ("localLoss", "4 * η", "3 * η"),
    ("localLoss", "(n : ℝ)^4", "(n : ℝ)^3"),
    ("graph", "≤ 153 / 500", "≤ 152 / 500"),
    ("graph", "IntegerCheck dataRaw 153 500", "IntegerCheck dataRaw 154 500"),
    ("strict", "IntegerCheck dataRaw 153 500", "IntegerCheck dataRaw 152 500"),
    ("sharper", "≤ 478081446189 /", "≤ 478081446188 /"),
    ("sharper", "500 * f6 n", "501 * f6 n"),
    ("pointwise", "H.chromaticNumber = 6", "H.chromaticNumber = 5"),
    ("pointwise", "500 * H.edgeSet.ncard", "501 * H.edgeSet.ncard"),
    ("pointwise", "IntegerCheck dataRaw 478081446189", "IntegerCheck dataRaw 478081446190"),
]


def run(path, structured=False):
    return subprocess.run(
        ["lean", "-j1", "-s65536", "-DwarningAsError=true",
         *(["--json"] if structured else []), str(path)],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600,
    )


def inventory(name):
    text = Path(name + ".lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", text):
        raise SystemExit(f"Inspect proof source {name}")
    scopes = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            scopes.append(line.split()[1])
        if line.startswith("end ") and scopes and line[4:] == scopes[-1]:
            scopes.pop()
        if line.startswith("theorem "):
            yield ".".join([*scopes, line.split()[1]])


def positive():
    names = [name for module in MODULES for name in inventory(module)]
    checks = list(inventory("SignAudit"))
    if len(names) != 198 or len(checks) != 14 or len(set(names + checks)) != 212:
        raise SystemExit("Unexpected theorem inventory")
    path = Path("SignAudit.lean")
    result = run(path)
    print(result.stdout, end="")
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      result.stdout)
    if (result.returncode or [k for k, _ in rows] != names + checks
            or any(s and not set(s.split(", ")) <= STANDARD for _, s in rows)):
        raise SystemExit("Failure in the positive signatures or axiom reports")
    print(f"Checked {len(names)} proofs and {len(checks)} independent signatures")
    return path.read_text(encoding="utf-8")


def negative(audit):
    body = audit[:audit.index("theorem tableB ")]
    lines = {}
    for idx, (name, old, new) in enumerate(CHANGES):
        match = re.search(rf"^theorem {name}\s", audit, re.M)
        lo = match.start()
        hi = audit.index("\n\n", lo)
        stmt, sep, term = audit[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old) != 1 or old == new or "\n" in term:
            raise SystemExit(f"Ambiguous change in {name}: {old}")
        body += stmt.replace(f"theorem {name}", f"theorem bad{idx}").replace(old, new) + sep
        lines[body.count("\n") + 1] = (name, old, new)
        body += term + "\n\n"
    body += "end SignAudit\n"
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        path = Path(scratch, "Control.lean")
        path.write_text(body, encoding="utf-8")
        bad = run(path, True)
    errors = [json.loads(s) for s in bad.stdout.splitlines() if s.strip()]
    if (bad.returncode != 1 or len(errors) != len(CHANGES)
            or Counter(m["pos"]["line"] for m in errors) != Counter(lines.keys())
            or any(m["severity"] != "error" or "type mismatch" not in m["data"].lower()
                   for m in errors)):
        for m in errors:
            print(m['pos']['line'], lines.get(m['pos']['line']), m["data"][:120])
        raise SystemExit("Unexpected negative control result")
    for name, old, new in lines.values():
        print(f"Rejected {name} with {old!r} changed to {new!r}")
    print(f"All {len(CHANGES)} altered signatures rejected on the original proof lines")


if __name__ == "__main__":
    negative(positive())
