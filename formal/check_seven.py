#!/usr/bin/env python3
"""Check all Section 5 proof signatures, dependencies and adversarial mutations."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = """SevenWords SevenExclusions SevenAverage SevenPatterns SevenBlocks
SevenTriangle SevenFour SevenLimit SevenFinal SevenData SevenInteger SevenLDL
SevenInput SevenTheorem SevenDistinct SevenMeans SevenGraph""".split()
EXTERNAL = ["signed_triangle", "Frame.score_full", "five_count", "join_count", "typical"]

# The proof term stays fixed. Each mutation changes one mathematical expression.
CHANGES = [
    ("collisions", "21 *", "20 *"),
    ("collisions", "ℝ)^6", "ℝ)^5"),
    ("collisions", "¬ Function.Injective", "Function.Injective"),
    ("edges", "ℝ)^5", "ℝ)^6"),
    ("edges", "G.edgeCount : ℝ", "2 * G.edgeCount : ℝ"),
    ("omissions", "5040 *", "5039 *"),
    ("omissions", "ℝ)^2", "ℝ)^3"),
    ("omissions", "+ (G.joins.card : ℝ)", "- (G.joins.card : ℝ)"),
    ("sign", "0 ≤", "0 <"),
    ("gate", "z ∈ G.Y b a c", "z ∈ G.Y a b c"),
    ("gate", "w ∈ G.Y a b c", "w ∈ G.Y b a c"),
    ("gate", "G.adj z w", "¬ G.adj z w"),
    ("gate", "localT a b c x y", "localT a b c y x"),
    ("ldl", "0 ≤ bilinear", "0 < bilinear"),
    ("blocks", "0 ≤", "0 >"),
    ("row", "306552", "306551"),
    ("row", "fourScore r j", "fourScore r (j + 1)"),
    ("weights", "2784602576897145264", "2784602576897145263"),
    ("weights", "G.samplingError b", "G.samplingError (b + 1)"),
    ("reordering", "2 * 100000000000000", "2 * 100000000000001"),
    ("reordering", "2 * 100000000000000", "100000000000000"),
    ("denominator", "42 * 5040", "42 * 5039"),
    ("denominator", "patternEdges p / 42", "patternEdges p / 21"),
    ("row", "G.samplingError b) ≤", "G.samplingError b) <"),
    ("integer", "(153 : ℤ)", "(152 : ℤ)"),
    ("sharp", "∀ᶠ n : ℕ in atTop", "∀ᶠ n : ℕ in atBot"),
    ("effective", "(n : ℝ)^5", "(n : ℝ)^6"),
    ("effective", "(n : ℝ)^6", "(n : ℝ)^5"),
    ("effective", "(n : ℝ)^7", "(n : ℝ)^8"),
    ("effective", "(n : ℝ)^3", "(n : ℝ)^2"),
    ("effective", "exceptional b", "exceptional (b + 1)"),
    ("graphClass", "Number = 6", "Number = 5"),
    ("graphClass", "deleteEdges {e}", "deleteEdges ∅"),
    ("extrema", "Six H ∧", "strictSix H ∧"),
    ("emptyOrder", "f6 n = 0", "f6 n = 1"),
    ("paper", "ℝ)^2", "ℝ)^3"),
    ("paper", "≤ 153 / 500", "< 153 / 500"),
    ("paper", "≤ 153 / 500", "≤ 1 / 4"),
    ("paper", "limsup", "liminf"),
    ("paper", "atTop", "atBot"),
    ("graph", "maximumSix n", "maximumSix (n+1)"),
    ("stricter", "strictMaximum n", "maximumSix n"),
    ("sharp", "≤ 478081446189 /", "≤ 478081446188 /"),
    ("sharp", "500 * f6 n", "501 * f6 n"),
    ("sharp", "< 153 * n^2", "< 152 * n^2"),
    ("edgeMean", "(n : ℝ) - 1", "(n : ℝ) - 2"),
    ("edgeMean", "orderedMean", "orderedSum"),
    ("distinctOrbit", "2 * 100000000000000", "2 * 100000000000000 * 5040"),
    ("orderedErrors", "-ε ≤", "ε ≤"),
    ("orderedErrors", "G.excluded u", "¬ G.excluded u"),
    ("distinctBound", "153 / 500 + ε", "153 / 500 - ε"),
    ("distinctBound", "(n : ℝ) - 1", "(n : ℝ) + 1"),
]


def require(test, message):
    if not test:
        raise RuntimeError(message)


def inventory():
    names = ["Erdos917.Critical." + key for key in EXTERNAL]
    for module in [*MODULES, "SevenAudit"]:
        source = Path(module + ".lean").read_text()
        require(not re.search(r"\b(sorry|axiom|admit|sorryAx|unsafe|native_decide|run_cmd|implemented_by)\b",
                              source), f"Unexpected proof shortcut in {module}")
        stack = []
        for line in source.splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
                stack.pop()
            elif line.startswith("theorem "):
                names.append(".".join([*stack, line.split()[1]]))
        require(not stack, f"Unclosed namespace in {module}")
    require(len(names) == len(set(names)) == 148, "Unexpected theorem inventory")
    return names


def run(path, structured=False):
    return subprocess.run(["lean", "-j1", "-s65536", "-DwarningAsError=true",
                           "-Dformat.width=1000000", *(["--json"] if structured else []), str(path)],
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=360)


def check_reports(output, names):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                      output)
    require([name for name, _ in rows] == names, "Missing, duplicate or out-of-order axiom report")
    for name, group in rows:
        deps = {x.strip() for x in group.split(",") if x.strip()}
        require(deps <= STANDARD, f"Unexpected axiom for {name}")


def main():
    names = inventory()
    path = Path("SevenAudit.lean")
    audit = path.read_text()
    good = run(path)
    print(good.stdout, end="")
    require(good.returncode == 0, "Positive signature check failed")
    check_reports(good.stdout, names)
    count = len(re.findall(r"^theorem ", audit, re.M))
    require(count == 24, "Unexpected signature count")
    print(f"Checked {len(names)} axiom reports and {count} positive signatures.")
    source = audit[:audit.index("theorem collisions ")]
    lines = {}
    for idx, (name, old, new) in enumerate(CHANGES):
        start = audit.index("theorem " + name + " ")
        stop = audit.index("\n\n", start)
        head, sep, term = audit[start:stop].partition(" :=\n")
        require(sep and head.count(old) == 1 and old != new and "\n" not in term,
                f"Ambiguous mutation of {name} at {old}")
        source += head.replace("theorem " + name + " ", f"theorem bad{idx} ").replace(old, new) + sep
        lines[source.count("\n") + 1] = (name, old, new)
        source += term + "\n\n"
    source += "end SevenAudit\n"
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        adversarial = Path(scratch) / "Reject.lean"
        adversarial.write_text(source)
        bad = run(adversarial, True)
    errors = [json.loads(row) for row in bad.stdout.splitlines() if row.strip()]
    if bad.returncode != 1 or len(errors) != len(CHANGES) or \
       Counter(e["pos"]["line"] for e in errors) != Counter(lines.keys()) or \
       any(e["severity"] != "error" or "type mismatch" not in e["data"].lower() for e in errors):
        for e in errors:
            n = e["pos"]["line"]
            print(n, lines.get(n), e["data"][:180])
        print("Missing proof-line rejections", [lines[i] for i in lines if i not in
              {e["pos"]["line"] for e in errors}])
        raise RuntimeError("Unexpected mutation result")
    for name, old, new in lines.values():
        print(f"Rejected {name} with {old!r} changed to {new!r}")
    print(f"All {len(CHANGES)} changed types were rejected on their proof lines.")


if __name__ == "__main__":
    main()
