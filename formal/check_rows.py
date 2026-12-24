#!/usr/bin/env python3
"""Read the printed integers through the existing checker and prove each lookup in Lean."""
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


def claims(article):
    saved = sys.argv
    path = article / "checks" / "trace_terms.py"
    try:
        sys.argv = [str(path), str(article)]
        rows = runpy.run_path(str(path))["printed_tables"]()
    finally:
        sys.argv = saved
    for name in "BC":
        c, b, price = rows[name]
        r = f"Row.{name}"
        for key in c:
            s, t, overlap = map(int, key)
            full = price[1] if s == overlap == 1 and t > 1 else b.get(key, 0)
            yield f"{r}.c {key} = ({c[key]} : ℤ)", "decide"
            yield f"{r}.b {key} = {b.get(key, 0)}", "decide"
            yield f"{r}.full {key} = {full}", "simp [Row.full, Row.singletonKey]; decide"
        yield f"{r}.u = {price[1]}", "decide"
        for s in (2, 3, 4):
            yield f"{r}.p {s} = {price[s]}", "decide"


def main(article):
    rows = list(claims(article))
    if len(rows) != 110:
        raise SystemExit("Unexpected number of row entries")
    text = "import FourRows\nopen Erdos917.Critical\n"
    text += "".join(f"example : {prop} := by {tactic}\n" for prop, tactic in rows)
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        path = Path(scratch, "Printed.lean")
        path.write_text(text, encoding="utf-8")
        subprocess.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                       check=True, timeout=360)
    print(f"Checked {len(rows)} Lean lookups against the printed tables, including the full edge row")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1])
