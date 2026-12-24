#!/usr/bin/env python3
"""Read the literal data from the Lean sources and recover the original JSON bytes."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

PIN = "6138e3aa1bda37f4ce4a7a66a8177ef52bbc0a110c0865e7c4293828c2cc0171"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def body(src, name):
    marker = f"@[expose] def {name} "
    require(src.count(marker) == 1, f"Missing or repeated definition {name}")
    definition = src.split(marker)[1].split(":=\n", 1)[1].split("\n\n")[0]
    return " ".join(definition.split())


def weights(src, integer):
    expr = body(src, "scoreZ" if integer else "fullScore").split(" + ")
    end = "Z" if integer else ""
    require(len(expr) == 6 and expr[-1] == f"∑ i, (blocks i).value{end} p", "Block sum")
    terms = []
    tag = "Z" if integer else "Score"
    for item in expr[:4]:
        match = re.fullmatch(rf"(\d+) \* four{tag} \.([BC]) (\d+) p", item)
        require(match, "Clique term")
        weight, row, j = match.groups()
        terms.append([row, int(j), int(weight)])
    args = "p" if integer else "p q"
    triangle = re.fullmatch(rf"(\d+) \* triangle{tag} {args}", expr[4])
    require(triangle, "Triangle term")
    return terms + [["T", int(triangle[1])]]


def matrices(src):
    # Follow the row references and the dispatch table in the source.
    rows = {name: json.loads(values) for name, values in re.findall(
        r"^@\[expose\] def (dataRow\d+_\d+) : Array ℤ := #(\[[-\d,]+\])$", src, re.M)}
    require(len(rows) == 886, "Matrix row count")
    entries = re.findall(
        r"^@\[expose\] def (dataBlock\d+) : RawBlock :=\n"
        r"  ⟨(\d+),(\d+),rfl,(\d+),#(\[[-\d,]+\]),\n"
        r"    #\[([a-zA-Z0-9_,]+)\]⟩$", src, re.M)
    blocks = {}
    for name, r, k, mask, lookup, refs in entries:
        require(int(r) + 2 * int(k) == 7, "Wrong extension size")
        blocks[name] = [int(r), int(mask), json.loads(lookup),
                        [rows.pop(ref) for ref in refs.split(",")]]
    require(not rows and len(blocks) == 57, "Unused row or missing block")
    cases = body(src, "dataRaw").split(" | ")
    require(len(cases) == 58 and cases[0] == "match i.val with", "Dispatch size")
    result = []
    for idx, arm in enumerate(cases[1:]):
        val, ref = arm.split(" => ")
        require(val == ("_" if idx == 56 else str(idx)), "Dispatch key")
        result.append(blocks[ref])
    return result


def compare(src):
    integer = src["Integer"]
    terms = weights(integer, True)
    require(terms == weights(src["Final"], False), "Real and integer weights differ")
    scale = re.search(r"\* 5040 \* (\d+) \+ 21 \*", body(integer, "numerator"))
    require(scale, "Numerator")
    require(body(src["Average"], "orbitScore").endswith(f"/ (2 * {scale[1]} * 5040)"),
            "Permutation denominator")
    data = {"scale": int(scale[1]), "terms": terms, "blocks": matrices(src["Input"])}
    recovered = (json.dumps(data, separators=(",", ":")) + "\n").encode()
    require(sha256(recovered).hexdigest() == PIN, "Recovered certificate digest mismatch")
    return len(recovered)


def main(root):
    src = {name: (root / f"Seven{name}.lean").read_text(encoding="utf-8")
           for name in ["Average", "Final", "Integer", "Input"]}
    total = compare(src)
    print(f"Recovered the {total} certificate bytes from the Lean sources. SHA-256 {PIN}.")
    cases = [
        ("Input", "61194412243492", "61194412243493", "Recovered certificate digest mismatch"),
        ("Input", "⟨1,3,rfl,0,#[1,2", "⟨1,3,rfl,0,#[2,1", "Recovered certificate digest mismatch"),
        ("Input", "| 0 => dataBlock0", "| 0 => dataBlock1", "Recovered certificate digest mismatch"),
        ("Final", "5565227298197", "5565227298198", "Real and integer weights differ"),
        ("Average", "2 * 100000000000000 * 5040", "2 * 100000000000000 * 5039",
         "Permutation denominator"),
    ]
    for file, old, new, expected in cases:
        require(src[file].count(old) == 1, f"Ambiguous input change at {old}")
        try:
            compare({**src, file: src[file].replace(old, new)})
        except ValueError as exc:
            require(str(exc) == expected, "Unexpected readback rejection")
        else:
            raise RuntimeError("Missed altered certificate data")
    print(f"Rejected all {len(cases)} deliberate edits to the Lean data or weights.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
