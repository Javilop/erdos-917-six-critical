#!/usr/bin/env python3
"""Compare the mathematical group inventory and all ordered token costs with flowBCcheck.cpp."""
from collections import Counter
from itertools import chain, combinations, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from trace_terms import CHECKS, printed_tables, require

ALL = frozenset(range(4))
EMPTY = frozenset()


class Vertex(NamedTuple):
    missing: frozenset
    touched: frozenset = EMPTY
    parent: frozenset = EMPTY
    special: frozenset = EMPTY
    fixed: frozenset = EMPTY       # (pivot, forced colour) pairs

    @property
    def forced(self):
        return frozenset(i for _, i in self.fixed)


def subsets(items):
    return (frozenset(c) for k in range(len(items)+1) for c in combinations(items, k))


def groups():
    # A vertex is a Vertex tuple. A formal surplus symbol is just its index.
    for S in subsets(ALL):
        if len(S) < 2:
            continue
        for T in ([EMPTY] if len(S) == 2 else subsets(S)):
            for L in subsets(S - T):
                labels = sorted(L)
                for targets in product(*(ALL - {k} for k in labels)):
                    touch = dict(zip(labels, targets))
                    fixed = set()
                    for j in ALL - S:
                        R = {k for k in S - T if k not in L or touch[k] == j}
                        if not R:
                            break
                        if len(R) == 1:
                            fixed.add((j, next(iter(R))))
                    else:
                        special = L & {i for _, i in fixed}
                        core = [Vertex(S, T, special=special, fixed=frozenset(fixed))]
                        for k, i in touch.items():
                            pair = frozenset((i, k))
                            core.append(Vertex(pair, frozenset([i]), frozenset([k]),
                                               fixed=frozenset((j, k) for j in ALL - pair)))
                        counts = Counter(chain.from_iterable(v.touched for v in core))
                        for extra in product(*(range(counts[i]+1) for i in range(4))):
                            group = core.copy()
                            for i in ALL:
                                group += [i] * extra[i]
                                group += [Vertex(frozenset([i]))] * (counts[i] - extra[i])
                            yield group


def ordered(row, z, w):
    c, b, price = row
    if isinstance(z, int):
        return 0
    s = len(z.missing)
    if isinstance(w, int):
        labels = z.missing if s == 1 else z.forced
        return -price[s] if w in labels else 0
    t = len(w.missing)
    if s > t:
        return 0
    key = f"{s}{t}{len(z.missing & w.missing)}"
    forbidden = (z.fixed & w.fixed or z.special & w.parent or
                 w.special & z.parent or z.special & w.special)
    if s == 1 or forbidden:
        return c[key]
    pay = (price[s] * len(z.forced & w.touched) +
           price[t] * len(w.forced & z.touched))
    value, remainder = divmod(pay, 1 + (s == t))
    require(not remainder, ("nonintegral price", z, w))
    return c[key] - max(0, b.get(key, 0) - value)


# Keep the original constructors, types, enumeration and scoring function.
# In a temporary copy replace only the final pair sweep by a dump of local data.
DUMP = r"""
    cout << types.size() << " " << groups.size() << "\n";
    for (auto v: types) {
        cout << v.S << ' ' << v.T << ' ' << v.par << ' ' << v.special << ' ' << v.F;
        for (auto x: v.forced) cout << ' ' << x;
        cout << "\n";
    }
    for (auto g: groups) {
        for (auto x: g) cout << x << ' ';
        cout << "\n";
    }
    for (const Table* t: {&B,&C}) for (int i=0; i<int(types.size()); ++i) {
        for (int j=0; j<int(types.size()); ++j) cout << t->ordered(i,j) << ' ';
        cout << "\n";
    }
}
"""


def probe():
    source = (CHECKS / "flowBCcheck.cpp").read_text(encoding="utf-8")
    keep, marker, _ = source.partition("return B.check() && C.check()")
    require(marker, "group verifier entry point")
    with tempfile.TemporaryDirectory() as tmp:
        cpp, exe = Path(tmp)/"probe.cpp", Path(tmp)/"probe"
        cpp.write_text(keep + DUMP, encoding="utf-8")
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", str(cpp), "-o", str(exe)], check=True)
        return iter(subprocess.check_output([str(exe)], text=True).splitlines())


def run():
    result = probe()
    require(next(result) == "6899 groups", "C++ count")
    n, size = map(int, next(result).split())
    tokens = []
    def unpack(x):
        return frozenset(i for i in ALL if x & (1 << i))
    for k in range(n):
        S, T, parent, special, F, *fixed = map(int, next(result).split())
        forced = frozenset((j, i) for j, mask in enumerate(fixed) for i in unpack(mask))
        v = Vertex(unpack(S), unpack(T), unpack(parent), unpack(special), forced)
        require(v.forced == unpack(F), ("forced set", k))
        tokens.append(k if k < 4 else v)
    ids = {v: i for i, v in enumerate(tokens)}
    require(len(ids) == n, "duplicate tokens")
    cpp = Counter(tuple(sorted(map(int, next(result).split()))) for _ in range(size))
    expected = Counter(tuple(sorted(ids[v] for v in g)) for g in groups())
    require(cpp == expected, "group multisets")
    print(size, "groups agree, including multiplicities")
    for name, row in printed_tables().items():
        for i, z in enumerate(tokens):
            actual = list(map(int, next(result).split()))
            require(actual == [ordered(row, z, w) for w in tokens], ("ordered", name, i))
        print(name, n*n, "ordered token costs agree")
    require(next(result, None) is None, "unexpected trailing data")


if __name__ == "__main__":
    run()
