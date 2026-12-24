#!/usr/bin/env python3
"""Check the exact matrix identities, exclusion conventions and reported rational maximum."""
import argparse
from fractions import Fraction as F
import hashlib
from itertools import combinations, permutations
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from seven_input import DIGEST, render, require

HERE = Path(__file__).resolve().parent
PINS = {
    "proof.json": DIGEST,
    "flowBCcheck.cpp": "7f03a977c8e2bbd40f5fd6d3e09394a2ef07affb66c8d1142f9e696eb3e26433",
    "alternate.py": "ab4fd73d5116ec43e56599dd58092fcd25aee31fadf5098daab4c0ceb4ea9d6d",
    "sums.cpp": "fae87798aec4ccddfdc5c8300c941634bbed0ad06dc90cf01e2a658220c9a13f",
}


def witness(matrix):
    """Produce positive rational factors, then check every reconstructed entry."""
    n = len(matrix)
    L = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    D = []
    for j in range(n):
        d = matrix[j][j] - sum(D[k] * L[j][k]**2 for k in range(j))
        require(d > 0, "Nonpositive pivot")
        D.append(F(d))
        for i in range(j + 1, n):
            a = matrix[i][j] - sum(D[k] * L[i][k] * L[j][k] for k in range(j))
            L[i][j] = F(a) / D[j]
    # The omitted terms have a structural zero in at least one of the two L entries.
    for i, row in enumerate(matrix):
        for j, a in enumerate(row):
            require(a == sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1)),
                    f"Factorization failed at {i},{j}")
    return len(D), n * n


def masks():
    """Compare patternBan with the two omission tests on labelled graphs."""
    pairs = list(combinations(range(7), 2))
    index = {pair: 1 << i for i, pair in enumerate(pairs)}

    def mask(edges):
        return sum(index[tuple(sorted(pair))] for pair in edges)

    def supersets(forms):
        result = set()
        for word in forms:
            unused = (2**21 - 1) ^ word
            extra = unused
            while True:
                result.add(word | extra)
                if extra == 0:
                    break
                extra = (extra - 1) & unused
        return result

    # The last ten pairs are the join requirements after the four-vertex clique.
    anchor = list(combinations(range(4), 2))
    join = anchor + [(4, 0), (4, 1), (4, 2), (6, 0), (6, 1), (6, 3),
                     (5, 0), (5, 1), (5, 4), (5, 6)]
    fives = {mask(combinations(order[:5], 2)) for order in permutations(range(7))}
    joins = {mask((order[i], order[j]) for i, j in join) for order in permutations(range(7))}
    require((len(fives), len(joins)) == (21, 252), "Incorrect base patterns")
    excluded = supersets(fives)
    require(len(excluded) == 34308, "Incorrect five-clique count")
    require(supersets(joins) - excluded == joins, "An extra join edge escaped the clique test")
    # Two universal vertices force every remaining degree to be two after their removal.
    # Enumerate residual labelled graphs on five vertices without using a cycle classification.
    residual = list(combinations(range(5), 2))
    regular = []
    for code in range(2**10):
        edges = [e for i, e in enumerate(residual) if (code >> i) & 1]
        if all(sum(v in e for e in edges) == 2 for v in range(5)):
            regular.append(edges)
    degree_test = set()
    for uv in pairs:
        rest = sorted(set(range(7)) - set(uv))
        base = mask(e for e in pairs if uv[0] in e or uv[1] in e)
        for edges in regular:
            degree_test.add(base | mask((rest[i], rest[j]) for i, j in edges))
    require(degree_test == joins, "Degree omissions do not coincide with the join test")
    require(2**21 - len(excluded | joins) == 2062592, "Incorrect labelled domain")
    print("Omission masks matched. K5 excludes 34308, the join excludes 252 more, 2062592 remain.")


def rejection_checks(raw):
    """Distinguish failures of authentication, diagonalization and reconstruction."""
    cases = [
        (lambda: render(raw + b" "), "Certificate digest mismatch"),
        (lambda: witness([[0]]), "Nonpositive pivot"),
        (lambda: witness([[1, 2], [2, 1]]), "Nonpositive pivot"),
        (lambda: witness([[1, 1], [0, 1]]), "Factorization failed at 0,1"),
    ]
    for action, expected in cases:
        try:
            action()
        except ValueError as exc:
            require(str(exc) == expected, "Unexpected reason for finite rejection")
        else:
            raise RuntimeError("Accepted invalid finite input")
    print(f"Rejected {len(cases)} altered finite inputs at the intended checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checks", type=Path, default=HERE.parent / "checks")
    args = parser.parse_args()
    checks = args.checks.resolve()
    for name, digest in PINS.items():
        require(hashlib.sha256((checks / name).read_bytes()).hexdigest() == digest,
                f"Unexpected input {name}")
    raw = (checks / "proof.json").read_bytes()
    rejection_checks(raw)
    data = json.loads(raw)
    totals = [witness(block[3]) for block in data["blocks"]]
    require(tuple(map(sum, zip(*totals))) == (886, 17836), "Wrong matrix dimensions")
    print("Reconstructed all 17836 matrix entries from 886 positive rational pivots.")
    masks()
    with tempfile.TemporaryDirectory() as work:
        groups = Path(work) / "groups"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-Wall", "-Wextra", "-std=c++20",
                        str(checks / "flowBCcheck.cpp"), "-o", str(groups)],
                       cwd=work, check=True, timeout=180)
        signs = subprocess.run([str(groups)], cwd=work, check=True, text=True,
                               stdout=subprocess.PIPE, timeout=360)
        print(signs.stdout, end="")
        require(signs.stdout.splitlines() == [
            "6899 groups",
            "23801550 pairs, 406 zero, all nonnegative",
            "23801550 pairs, 423 zero, all nonnegative",
        ], "Unexpected group enumeration or signs")
        result = subprocess.run([sys.executable, "-IB", str(checks / "alternate.py")], cwd=work,
                                check=True, text=True, stdout=subprocess.PIPE, timeout=600)
    print(result.stdout, end="")
    for line in ["Labelled graphs, tested 2062592, K5 34308, join 252",
                 "Largest score 478081446189/1562500000000",
                 "Independent check passed at 153/500"]:
        require(line in result.stdout.splitlines(), "Unexpected finite maximum or domain")
    require(F(153, 500) - F(478081446189, 1562500000000) == F(43553811, 1562500000000),
            "Wrong slack")


if __name__ == "__main__":
    main()
