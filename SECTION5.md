# From the finite certificate to the upper bound in Section 5

The target is [Theorem 1](paper.tex#L61) for the largest edge count of a six-chromatic graph on $n$ vertices whose chromatic number drops after deleting any edge. Isolated vertices are allowed. The maximum is zero when no such graph exists.

[SevenTheorem.lean](formal/SevenTheorem.lean) proves the following **conditional** theorem in Lean 4.36.0, using the [four-clique proofs](FOUR.md) and [triangle theorem](formal/TriangleSign.lean). The original interface takes four explicit numerical inputs. The [sign supplement](SIGN.md) discharges both group signs in Lean. Its [graph interface](formal/SignGraph.lean) therefore requires only the positive rational factorizations and the applicable seven-vertex integer inequality.

$$
\limsup_{n\to\infty} \frac{f_6(n)}{n^2}\le \frac{153}{500}.
$$

The [graph interface](formal/SevenGraph.lean) proves this also with Mathlib's `SimpleGraph.chromaticNumber`, `deleteEdges` and `edgeSet.ncard`. The theorem `attainable_eq` identifies the entire set of attainable edge counts. The theorem `strict_limsup` covers the convention that additionally requires a chromatic drop on deleting any vertex. The conjectured coefficient $1/4$ remains open.

## What enters the proof

All names below belong to `Erdos917.Critical`. The arguments of `paper_limsup` and `graph_limsup` can be inspected in [SevenAudit.lean](formal/SevenAudit.lean). The same inputs suffice for the uniform inequality `paper_effective`.

| Premise | Meaning | External evidence |
| --- | --- | --- |
| `Row.B.Sound`, `Row.C.Sound` | Each sum of the two ordered bills is nonnegative for [valid shapes](formal/FourShape.lean). Both are now proved by [Row.sound](formal/SignSound.lean). | [Group enumeration](checks/flowBCcheck.cpp), [cost comparison](checks/trace_groups.py) and [row lookup checks](formal/check_rows.py). |
| `∀ i, (dataRaw i).HasLDL` | For each of 57 integer matrices, rational matrices and positive rational pivots reconstruct every entry. [SevenLDL](formal/SevenLDL.lean) proves the real quadratic form is nonnegative by a sum of squares. | [seven_finite.py](formal/seven_finite.py) checks all 17,836 entries from 886 positive pivots by exact rational arithmetic. |
| `IntegerCheck dataRaw 153 500` | The [integer numerator](formal/SevenInteger.lean) satisfies the cross-multiplied bound on every admissible labelled Boolean edge word. | [alternate.py](checks/alternate.py) and [sums.cpp](checks/sums.cpp) test all 2,062,592 eligible labelled graphs. [check.py](checks/check.py) separately checks representatives of the 985 eligible orbits. |

The programs provide evidence for these premises outside the kernel. No validator output is imported as an axiom. The proof takes no additional assumptions on the distribution of seven-vertex samples, the frequency of good cliques, constants hidden in error terms, or the limiting argument.

[seven_input.py](formal/seven_input.py) authenticates [proof.json](checks/proof.json) by SHA-256, checks the five weights, scale, dimensions, index ranges and symmetry, and generates the Lean declarations for the actual 57 blocks. The data are generated in a temporary directory on every run. [seven_readback.py](formal/seven_readback.py) takes the reverse route. It reads the scale and weights from the real and integer formulas, follows the Lean dispatch table and matrix row references, and recovers all 298,114 original JSON bytes, including 2,528 signed lookups. The recovered SHA-256 must match the pinned digest. [SevenData](formal/SevenData.lean) interprets root and extension masks in lexicographic order, low bit first. A zero lookup contributes zero and a nonzero lookup gives a signed basis vector indexed from one. The order used to enumerate whole graphs in `check.py` is separate.

[SevenInteger](formal/SevenInteger.lean) proves that the $2^{21}$ Boolean words cover all symmetric loopless relations on seven positions. With $D=10^{14}$, the integer numerator is

$$
5040D\,e(H)+21\sum_{\sigma\in S_7} A(\sigma H).
$$

Theorem `normalized` proves that dividing by $42\cdot 5040 D$ gives exactly (9). The tests in [SevenPatterns](formal/SevenPatterns.lean) exclude a five-clique or the join of an edge with a five-cycle, allowing extra edges. The latter uses universal vertices 0 and 1 and cycle $2,4,5,6,3,2$. The [mask comparison](formal/seven_finite.py) checks that the 34,308 five-clique omissions absorb every strict supergraph of the join. The remaining 252 masks coincide with the degree test in the C++ verifier.

For a size check on the C++ integer arithmetic, every matrix entry has magnitude below $10^{18}$. Each clique value has magnitude at most $6894+2022$, and the triangle value has magnitude at most $1024+256+26^2$. The five weights therefore give $|A|<6\cdot10^{19}$ even after adding all 57 blocks. The absolute numerator is at most $21\cdot5040(D+6\cdot10^{19})$. Even multiplying this by $1562500000000$ stays below $2^{127}$. These bounds apply to the pinned data.

## Where the error goes

Write $b$ for a cap on the size of the exceptional vertex set $C$ at a good four-clique, including its roots. Let $X_b$ count ordered four-cliques admitting no such frame. The common error term in [SevenExclusions](formal/SevenExclusions.lean) is

$$
E_b=(b+1)n^6+X_b n^3.
$$

Start with all $n^7$ ordered lists, including repetitions. The score sees both adjacency and equality of sampled vertices. On a list of distinct vertices, the equality relation becomes equality of position indices, exactly as in the finite test. The set of pairs of relations on seven positions is finite, so one $M\ge 0$ bounds the score from above at every order.

1. [SevenWords](formal/SevenWords.lean) bounds the number of repeated lists by $21n^6$ and proves that the sum of the edge terms is $e(G)n^5$. Each unordered pair of positions contributes $2e(G)n^5/42$.
2. [SevenExclusions](formal/SevenExclusions.lean) bounds excluded lists by $21n^6+5040(n^2 N_5+N_J)$ using the ordered five-clique and join counts. The [four-clique estimates](formal/FourBan.lean) give $N_5\le X_b n+bn^4$ and $N_J\le X_b n^3+3bn^6$, so the total is at most $20160 E_b$.
3. [SevenBlocks](formal/SevenBlocks.lean) splits the list into the roots and two independent extensions of equal length. For fixed roots the sum over both extensions is $v^{\mathsf T}Qv$ with $v$ the sum of their common lookup vectors. [SevenTriangle](formal/SevenTriangle.lean) sums the gated triangle term to the signed bound times the count of edges from $Y_2$ to $Y_1$. Its equality tests keep roots out of the triangle sets even on repeated lists. Both totals are nonnegative.
4. [SevenFour](formal/SevenFour.lean) uses `Frame.score_full` outside $C$, where the pair total is at least $-300000(|C|+1)n$. Restoring two strips of pairs costs at most $2\cdot3276|C|n$. The selector at position 6 can range over every vertex, since its count lies in $[0,n]$. Each of the four totals is therefore at least $-306552 E_b$.
5. [SevenFinal](formal/SevenFinal.lean) inserts all five weights. The full score sum is at least $-L E_b$, with $L=2784602576897145264$. In [SevenAverage](formal/SevenAverage.lean), every permutation preserves the list sum, so the factor $5040$ cancels. An excluded list costs at most $1+M$. The result holds simultaneously for all orders, graphs and cutoffs,

$$
 e(G)n^5\le c n^7 + R E_b,\qquad
 R=20160(1+M)+\frac{L}{2D}.
$$

[FourTypical](formal/FourTypical.lean) proves via triangle removal that for any fixed $0<\eta<1$, all sufficiently large $n$ and every such graph admit $b\le 4\eta n+4$ with $X_b\le24\eta n^4$. Thus $E_b/n^7\le28\eta+5/n$. Given $\varepsilon>0$, [SevenLimit](formal/SevenLimit.lean) chooses $\delta=\varepsilon/(R+1)$, then $\eta=\min(1/2,\delta/56)$, then $n$ beyond the removal threshold and $10/\delta$. The threshold works for all graphs of that order. Maximizing over the bounded set of attainable natural edge counts, including the empty case, gives the eventual bound $f_6(n)/n^2\le c+\varepsilon$ and hence the real limsup bound.

## The distribution used in the paper

The argument above proves the theorem directly. Two additional files check the [paper's original averaging argument](paper.tex#L729) on ordered lists of **seven distinct vertices**.

* [SevenDistinct](formal/SevenDistinct.lean) proves that each fixed pair of positions is uniform on the ordered pairs of distinct vertices. For $n\ge7$ the sample is nonempty and `distinct_edges` gives $\mathbb E[e(H)/42]=e(G)/(n(n-1))$ exactly.
* [SevenMeans](formal/SevenMeans.lean) bounds the decrease of the score sum upon discarding repeated lists by $21Mn^6$. At $n\ge42$ at least half the lists survive. Theorem `ordered_limits` proves that for each $\varepsilon>0$, all sufficiently large orders and every graph at those orders satisfy both $\mathbb E[A]\ge-\varepsilon$ and $\Pr(\text{excluded})\le\varepsilon$ in this distribution. Theorem `ordered_orbit` accounts for the multiplicity of the permutation sum after conditioning. Applying (9) yields `paper_ordered`, the eventual upper bound $e(G)/(n(n-1))\le153/500+\varepsilon$.

## Using the exact finite maximum

Theorem `data_maximum` substitutes `IntegerCheck dataRaw 478081446189 1562500000000` for the printed threshold. Both finite verifiers report this value. The same proof gives

$$
\limsup_{n\to\infty} \frac{f_6(n)}{n^2}
\le \frac{478081446189}{1562500000000}
= \frac{153}{500}-\frac{43553811}{1562500000000}.
$$

Taking half the positive slack proves the strict integer inequality $500f_6(n)<153n^2$ for all sufficiently large $n$. This uses the sharper finite input and makes no claim about the first order at which the strict inequality holds.

## Reproduction

Use the repository's [Lean 4.36.0 toolchain](formal/lean-toolchain), [pinned Mathlib](formal/lake-manifest.json), Python 3.10 or later, and a C++20 compiler supporting signed 128-bit integers. Run from the repository root with the [four-clique files](FOUR.md) present.

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}; $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
bash check-seven.sh
```

[check-seven.sh](formal/check-seven.sh) builds `TriangleSign`, `FourScore` and `FourTypical`. It regenerates and byte-compares the data, runs the group enumeration and the alternate labelled-graph verifier, and checks four invalid finite inputs plus five deliberate changes to the Lean data or weights. It builds all 17 Section 5 proof and data modules afresh, checks [the signatures](formal/SevenAudit.lean) and runs `leanchecker -v --fresh SevenGraph`. Logs are in `formal/logs/seven-*.txt`. To reuse a prebuilt dependency tree, set `LEAN_PATH` to those exact imports and pass `--prebuilt`. This still rebuilds all Section 5 modules.

[check_seven.py](formal/check_seven.py) audits 148 reports comprising 119 Section 5 theorems, five earlier results and 24 independently restated signatures. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. All 52 altered types must fail with a type mismatch on the original proof line. These controls check the fit of each proof to its statement. Rejection alone does not disprove a changed statement. The [existing certificate guide](CHECKING.md) and [four-clique guide](FOUR.md) describe the separate comparisons with the article and the second finite verification route.

This supplement follows Javi Lopez's [paper](paper.pdf) and the [certificate and original verification files](https://github.com/Javilop/erdos-917-six-critical/tree/019e0e08f42216451d391697577c7e263bd7789e). The four-clique and triangle arguments build on [ToskElCalcetin's earlier bound](https://erdosproblemaday.com/submission/j5vwu9) and the counting argument of [Davis](https://github.com/1337isnot1337/solved-conjectures/blob/8e733bbc3936d8374820cef069f4a1e4ca0ed49c/research/erdos-917-six-critical/PROOF.md#counting-lemma). OpenAI Codex (GPT-6) developed these Lean proofs and accompanying checks under Javi Lopez's direction. No independent human verification is claimed.
