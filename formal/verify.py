#!/usr/bin/env python3
"""Check axiom reports, public statements and deliberately altered conclusions."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = "Bridge Critical Column Layers Price Half Palette Stripes Totals Quarter TriangleSign TriangleBound".split()

CHANGES = [
    ("conditions", "G.adj b c", "G.adj b b"),
    ("deletion", "i=x ∧ j=y", "i=y ∧ j=y"),
    ("deletion", "i=y ∧ j=x", "i=x ∧ j=x"),
    ("rank", "U.card -", "U.card +"),
    ("rank", "W.card -", "W.card +"),
    ("rank", "≤ G.miss", "= G.miss"),
    ("rank", "G.touch W b a c", "G.touch W a b c"),
    ("independent", "2 * U.card", "3 * U.card"),
    ("independent", "2 * W.card", "3 * W.card"),
    ("independent", "G.X a b c", "G.Y a b c"),
    ("injection", "G.shared B r s", "G.shared B r r"),
    ("injection", "- B.card", "- B.card - 1"),
    ("cost", "2 * B.card", "3 * B.card"),
    ("cost", "G.defect B s", "G.defect B r"),
    ("demands", "d - G.defect", "d + G.defect"),
    ("demands", "card * d", "card + d"),
    ("prices", " * p r ≤", " * q r ≤"),
    ("prices", " d * q w", " d * p w"),
    ("half", "2 * G.miss A B", "3 * G.miss A B"),
    ("half", "4 * G.miss U B", "3 * G.miss U B"),
    ("half", "2 * B.card", "3 * B.card"),
    ("quarter", "2 * U.card", "3 * U.card"),
    ("quarter", "2 * W.card", "3 * W.card"),
    ("quarter", "4*G.miss", "3*G.miss"),
    ("quarter", "G.X b a c", "G.Y b a c"),
    ("full", "2*(G.Y a b c).card", "3*(G.Y a b c).card"),
    ("full", "2*(G.Y b a c).card", "3*(G.Y b a c).card"),
    ("full", "≤ 4 *", "≤ 3 *"),
    ("signedTerm", "1024", "1023"),
    ("signedTerm", "256", "257"),
    ("signedTerm", "8*(d+e)", "8*(d-e)"),
    ("signedTerm", "5*(r+s)", "4*(r+s)"),
    ("signedTerm", "^2", "^3"),
    ("raw", "2*Y₁.card", "3*Y₁.card"),
    ("raw", "2*Y₂.card", "3*Y₂.card"),
    ("raw", "≤ 4 *", "≤ 3 *"),
    ("raw", "¬adj x a", "adj x a"),
    ("raw", "¬adj x b", "adj x b"),
    ("raw", "adj x b ∧ adj x c", "adj x b ∨ adj x c"),
    ("raw", "adj x a ∧ adj x c", "adj x a ∨ adj x c"),
    ("raw", "¬adj x y", "adj x y"),
]

def run(path,structured=False):
    return subprocess.run(["lean","-j1","-s65536","-DwarningAsError=true",
                           *(["--json"] if structured else []),str(path)],
                          text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)


def expected():
    for m in MODULES:
        prefix = {"Bridge":"Bridge.", "Totals":"Totals.", "TriangleBound":""}.get(m, "Critical.")
        content = Path(m+".lean").read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",content):
            raise SystemExit("inspect proof source before continuing")
        for t in re.findall(r"^theorem (\S+)",content,re.M):
            yield "Erdos917."+prefix+t


def main():
    names = list(expected())
    if len(set(names)) != 66 or len(names) != 66:
        raise SystemExit("unexpected theorem inventory")
    path = Path("TriangleAudit.lean")
    audit = path.read_text(encoding="utf-8")
    good = run(path)
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      good.stdout)
    count = len(re.findall(r"^theorem ",audit,re.M))
    if (good.returncode or [k for k,_ in rows] != names or count != 13
            or any(s and not set(s.split(", "))<=STANDARD for _,s in rows)):
        print(good.stdout)
        raise SystemExit("axiom reports or signature checks failed")
    print(good.stdout,end="")
    print(f"Checked {len(rows)} axiom reports and {count} positive signatures")
    before = audit[:audit.index("theorem conditions ")]
    body = before
    lines = {}
    for idx, (name,old,new) in enumerate(CHANGES):
        if idx==3:
            body += "variable [Fintype V]\n\n"
        lo = audit.index(f"theorem {name} ")
        hi = audit.index("\n\n", lo)
        stmt,sep,term = audit[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old)!=1 or old==new or "\n" in term:
            raise SystemExit(f"ambiguous change in {name}: {old}")
        stmt = stmt.replace(f"theorem {name} ", f"theorem bad{idx} ").replace(old,new)
        body += stmt+sep
        lines[body.count("\n")+1] = (name,old,new)
        body += term+"\n\n"
    body += "end TriangleAudit\n"
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        path = Path(scratch,"Control.lean")
        path.write_text(body,encoding="utf-8")
        bad = run(path,True)
    errors = [json.loads(s) for s in bad.stdout.splitlines() if s.strip()]
    if (bad.returncode != 1 or len(errors)!=len(CHANGES)
            or Counter(m["pos"]["line"] for m in errors)!=Counter(lines.keys())
            or any(m["severity"]!="error" or "type mismatch" not in m["data"].lower()
                   for m in errors)):
        for m in errors:
            print(m['pos']['line'],lines.get(m['pos']['line']),m["data"][:120])
        raise SystemExit("unexpected negative control result")
    for item in lines.values():
        print(f"Rejected {item[0]} with {item[1]!r} changed to {item[2]!r}")
    print(f"All {len(CHANGES)} altered signatures rejected on the proof lines")


if __name__=="__main__":
    main()
