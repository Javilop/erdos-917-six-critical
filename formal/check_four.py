#!/usr/bin/env python3
"""Check all local proofs, the independent statements and the adverse signature tests."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = """FourClique FourParents FourGroups FourForce FourSurplus FourSeats
FourPayment FourRows FourShape FourEncoding FourAggregate FourScore FourDirect
FourBan FourSparse FourMatching FourRemoval FourPositions FourTypical FourBound""".split()

# Each alteration keeps the original proof and changes just one expression.
CHANGES = [
    ("roots", "20 ≤", "21 ≤"),
    ("roots", "u ∉ K.C", "u ∈ K.C"),
    ("common", "G.adj y t", "G.adj y x"),
    ("colours", "∈ K.S y", "∈ K.T y"),
    ("untouched", ".card < (K.S", ".card = (K.S"),
    ("first", "= {x}", "= ∅"),
    ("first", "i ∈ K.T", "j ∈ K.T"),
    ("distinct", "K.spot x j i", "K.spot x i j"),
    ("independence", "¬G.adj", "G.adj"),
    ("chosen", "G.adj x z", "G.adj z z"),
    ("chosen", "K.S z \\ K.T z", "K.S z ∩ K.T z"),
    ("second", ": x = y", ": x = z"),
    ("centre", "¬K.IsParent z", "K.IsParent z"),
    ("dropped", "4 *", "3 *"),
    ("budget", "≤ 9", "≤ 8"),
    ("both", "x ∉ K.avoid w", "x ∈ K.avoid w"),
    ("ownDeletion", "Frame.cycle k (K.idx z k)", "K.idx z k"),
    ("available", "K.S z \\ K.T z", "K.S z ∩ K.T z"),
    ("forced", "(K.v k)", "(K.v j)"),
    ("clash", "¬G.adj", "G.adj"),
    ("ownDeletion", "¬G.adj", "G.adj"),
    ("specialParent", "¬G.adj", "G.adj"),
    ("specialCentres", "¬G.adj", "G.adj"),
    ("surplus", "5 * K.C.card", "4 * K.C.card"),
    ("surplus", "K.tau i", "K.used i"),
    ("surplus", " + 9", " + 8"),
    ("total", "36 *", "35 *"),
    ("total", "K.used i * K.tau i", "K.used i * K.used i"),
    ("seats", "A.chosen = D", "A.chosen = K.B"),
    ("nine", "≤ 9", "≤ 8"),
    ("price", "then 1 else 0", "then 0 else 1"),
    ("price", "K.F z ∩ K.T w", "K.T z ∩ K.T w"),
    ("payment", "2022 *", "2021 *"),
    ("encoding", "d.T ⊆ d.S", "d.S ⊆ d.T"),
    ("encoding", "d.extra i ≤ d.contacts i", "d.extra i = d.contacts i"),
    ("omitted", "24 *", "23 *"),
    ("substitution", "r.full z w", "r.b z w"),
    ("result", "270480", "270479"),
    ("result", "90990", "90989"),
    ("clique", "V)^4", "V)^3"),
    ("join", "V)^6", "V)^5"),
    ("join", "3 * b", "2 * b"),
    ("good", "4 * η", "3 * η"),
    ("good", "n : ℝ)^4", "n : ℝ)^3"),
    ("density", "n : ℝ)^5", "n : ℝ)^4"),
    ("density", "n : ℝ)^7", "n : ℝ)^6"),
    ("raw", "¬adj z", "adj z"),
    ("raw", "S z ∩ S w", "S z ∪ S w"),
    ("raw", "100 *", "10 *"),
    ("raw", "∑ w ∈ univ \\ C", "∑ w ∈ univ"),
    ("raw", "if adj z w", "if adj z z"),
    ("raw", "r.full", "r.b"),
    ("raw", "≤ (S w).card", "< (S w).card"),
]


def run(path, structured=False):
    return subprocess.run(
        ["lean", "-j1", "-s65536", "-DwarningAsError=true",
         *(["--json"] if structured else []), str(path)],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=360,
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
    checks = list(inventory("FourAudit"))
    if len(names) != 230 or len(checks) != 34 or len(set(names + checks)) != 264:
        raise SystemExit("Unexpected theorem inventory")
    path = Path("FourAudit.lean")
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
    body = audit[:audit.index("theorem roots ")]
    lines = {}
    for idx, (name, old, new) in enumerate(CHANGES):
        lo = audit.index(f"theorem {name} ")
        hi = audit.index("\n\n", lo)
        stmt, sep, term = audit[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old) != 1 or old == new or "\n" in term:
            raise SystemExit(f"Ambiguous change in {name}: {old}")
        body += stmt.replace(f"theorem {name} ", f"theorem bad{idx} ").replace(old, new) + sep
        lines[body.count("\n") + 1] = (name, old, new)
        body += term + "\n\n"
    body += "end FourAudit\n"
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
