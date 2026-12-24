#!/usr/bin/env python3
"""Check the dictionary from the paper to proof.json and check.py. Python 3.10+."""
from collections import defaultdict
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import combinations, product
import json
from pathlib import Path
import re
import sys
from unittest.mock import patch

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
TEX = (ROOT / "paper.tex").read_text(encoding="utf-8")
DATA = json.loads((CHECKS / "proof.json").read_text(encoding="utf-8"))


def require(ok, where):
    if not ok:
        raise ValueError(f"Mismatch at {where}")


def load(name):
    spec = spec_from_file_location(name, CHECKS / (name + ".py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def printed_tables():
    """Read the actual c, b, u and lambda columns of Lemma 8."""
    text = TEX.split(r"\label{eq:groups}", 1)[1].split(r"\end{lemma}", 1)[0]
    arrays = re.findall(r"^\s*str&([^\n]+)\\\\\\hline\s*B&([-\d&]+)\\\\\s*C&([-\d&]+)", text, re.M)
    require(len(arrays) == 3, "three tables of Lemma 8")
    ans = {}
    for j, name in enumerate("BC", 1):
        maps = [dict(zip(a[0].split("&"), map(int, a[j].split("&")), strict=True))
                for a in arrays]
        c = maps[0] | maps[1]
        b = maps[2]
        price = [0, b.pop("u"), b.pop(r"\lambda_2"), b.pop(r"\lambda_3"), 0]
        require((len(c), len(b)) == (17, 8), name)
        ans[name] = c, b, price
    return ans


def manifest():
    text = TEX.split(r"\label{lem:cert}", 1)[1].split(r"\end{array}", 1)[0]
    terms = [[k, int(i), int(w)] for k, i, w in re.findall(r"F_\{([BC]),(\d)\}&\s*(\d+)", text)]
    terms.append(["T", int(re.search(r"T&(\d+)", text)[1])])
    require(DATA["terms"] == terms and len(terms) == 5, "Lemma 9 weights")
    require(DATA["scale"] == 10**14 and "D=10^{14}" in TEX, "scale")
    blocks = DATA["blocks"]
    require(len(blocks) == 57 and sum(len(q) for _, _, _, q in blocks) == 886, "blocks")
    guide = (Path(__file__).resolve().parents[1] / "CHECKING.md").read_text(encoding="utf-8")
    require(all(json.dumps(t, separators=(",", ":")) in guide for t in terms), "guide terms")
    rows = defaultdict(list)
    for i, (r, m, _, matrix) in enumerate(blocks):
        rows[r, m].append(f"{i} ({len(matrix)})")
    for (r, m), fields in rows.items():
        require(f"| {r} | {m} | {', '.join(fields)} |" in guide, ("guide blocks", r, m))


def four(row, j, a, b, h, edge):
    # The masks in this function record NON-neighbours among the four roots.
    S, T, H = ({i for i in range(4) if x & (1 << i)} for x in (a, b, h))
    if not S or len(S) > len(T) or len(H) != j:
        return 0
    key = f"{len(S)}{len(T)}{len(S & T)}"
    c, costs, price = row
    charge = costs.get(key, 0)
    if len(S) == 1 and S < T:  # exactly one contribution to U
        charge += price[1]
    return c[key] - edge * charge


def triangle(a, b, edge):
    # These masks record neighbours. In paper notation Y_i misses just root i.
    def delta(mask, i):
        missed = {p + 1 for p in range(3) if not mask & (1 << p)}
        return 2 * (missed == {i}) - (i in missed)

    def ell(x):
        return 8 * (delta(x, 1) + delta(x, 2)) - 5 * (x in (5, 6))

    return (1024 * (a == 6 and b == 5 and not edge)
            - 256 * delta(a, 1) * delta(b, 2) + ell(a) * ell(b))


def wired_values(check, data, words):
    # Restrict only the outer graph loop of the published table() to the probes.
    def domain(*args):
        return words if args == (2**21,) else range(*args)
    with patch.object(check, "range", domain, create=True), redirect_stdout(StringIO()):
        return check.table(data)


def scalar_cases(terms):
    """Yield the actual seven-vertex graph word and the printed scalar value."""
    rows = printed_tables()
    for term in terms:
        if term[0] == "T":
            for a, b, e, c, d, f in product(range(8), range(8), range(2),
                                             range(8), range(8), range(2)):
                word = 7 + (a << 3) + (b << 6) + (e << 9) + (c << 10) + (d << 15) + (f << 20)
                active = (c, d, f) == (5, 6, 1)
                yield word, term[-1] * triangle(a, b, e) if active else 0
        else:
            name, j, weight = term
            for a, b, h, edge in product(range(16), range(16), range(16), range(2)):
                word = 63 + ((15 ^ a) << 6) + ((15 ^ b) << 10) + (edge << 14) + ((15 ^ h) << 15)
                yield word, weight * four(rows[name], j, a, b, h, edge)


def check_scalars(check):
    for term in DATA["terms"]:
        tests = list(scalar_cases([term]))
        # Deleting any root edge kills this term. Toggle all unused bits as well.
        root, unused = (3, [13, 14, 18, 19]) if term[0] == "T" else (6, [19, 20])
        word, value = next((x, z) for x, z in tests if z)
        tests += [(word ^ (1 << i), 0) for i in range(root)]
        tests.append((word | sum(1 << i for i in unused), value))
        words, expected = zip(*tests)
        got = wired_values(check, {"terms": [term], "blocks": []}, words)
        for word, z, actual in zip(words, expected, got, strict=True):
            require(z == actual, (term, word, z, actual))
        print("Scalar", term[:-1], len(tests), "probes passed")


def contraction(lookup, q, a, b):
    i, j = lookup[a], lookup[b]
    if not i or not j:
        return 0
    value = q[abs(i)-1][abs(j)-1]
    return value if (i > 0) == (j > 0) else -value


def check_blocks(check):
    by_root = defaultdict(list)
    for r, m, lookup, q in DATA["blocks"]:
        by_root[r, m].append((lookup, q))
    # check.blocks accumulates repeated root codes, even for signed lookups.
    assembled = check.blocks(DATA["blocks"])
    require(len(assembled) == 3, "three root sizes")
    for r, (root, left, right, tables) in zip((1, 3, 5), assembled, strict=True):
        k = (7-r)//2
        roots = list(range(r))
        pairs = list(combinations(roots, 2))
        def extra(start):
            return [(i, j) for i, j in combinations(roots + list(range(start, start+k)), 2)
                    if j >= r]
        # An arbitrary word is the disjoint union of three seven-bit chunks.
        for projection, edges in [(root, pairs), (left, extra(r)), (right, extra(r+k))]:
            for chunk, bits in product(range(3), range(128)):
                x = bits << (7*chunk)
                want = sum(1 << t for t, (i, j) in enumerate(edges)
                           if x & (1 << (j*(j-1)//2+i)))
                require(check.take(x, projection) == want, (r, edges, x))
        require(set(tables) == {m for size, m in by_root if size == r}, ("root codes", r))
        n = 1 << (r*k + k*(k-1)//2)
        for m, table in tables.items():
            for a, b in product(range(n), repeat=2):
                want = sum(contraction(look, q, a, b) for look, q in by_root[r, m])
                require(table[a][b] == want, ("block", r, m, a, b))
    print("All", len(by_root), "root tables and ordered extension pairs agree")


if __name__ == "__main__":
    manifest()
    verifier = load("check")
    check_scalars(verifier)
    check_blocks(verifier)
