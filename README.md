# An upper bound of 0.306 for six-critical graphs

**Javi Lopez · 24 December 2026**

[Paper](paper.pdf) · [TeX](paper.tex) · [Exact certificate](checks/proof.json) · [Guide to each certificate term](CHECKING.md) · [Triangles](formal/TriangleBound.lean) · [Four-cliques](FOUR.md) · [Group signs](SIGN.md) · [Averaging](SECTION5.md) · [Checks](https://github.com/Javilop/erdos-917-six-critical/actions)

The [original question, part (ii)](https://www.erdosproblems.com/917) asks whether the largest edge count satisfies $f_6(n)\sim n^2/4$. We obtain

$$\limsup_{n\to\infty} f_6(n)/n^2\le 153/500 = 0.306.$$

This is a partial result. The gap to $1/4$ remains open. The graph must have chromatic number six and admit a five-colouring after deleting any edge. Isolated vertices are allowed.

## Where to start with the extended formal proof

The [final Lean statement for Mathlib graphs](formal/SignGraph.lean) gives this bound under two finite numerical hypotheses. The [group sign proofs](SIGN.md) discharge both rows of Lemma 8 in the kernel. The companion programs also check the numerical inputs independently.

| Part of the argument | Proof and checks |
| --- | --- |
| Lemma 5 and Corollary 7 | [Typical cliques and the two negligible exceptions](formal/FourTypical.lean#L113) |
| The two injections and the forcing step of Lemma 8 | [First injection](formal/FourSurplus.lean#L45), [second injection](formal/FourParents.lean#L153), [forced colours](formal/FourForce.lean#L87) and [the reductions to two group tables](FOUR.md) |
| Both group signs of Lemma 8 | [Shape coverage and packed integer sums](SIGN.md), [kernel theorem for both rows](formal/SignSound.lean) and [the graph inequalities](formal/SignBound.lean) |
| Section 5 | [Both sampling conventions](formal/SevenMeans.lean), [limiting argument](formal/SevenTheorem.lean#L38) and [the numerical inputs](SECTION5.md) |

The two remaining hypotheses are positive rational factorizations of 57 matrices and the seven-vertex integer inequality. See [the certificate guide](CHECKING.md) for the comparison with the article. The exact maximum from the enumeration also gives a [slightly sharper coefficient](SECTION5.md) under the corresponding stronger integer inequality.

## Guide for checking the proof

* [Theorem 2](paper.tex#L105) is exact for every triangle. With the notation on page 1, any $U\subseteq Y_1$ and $W\subseteq Y_2$ miss at least $(2|U|-|X_1|)^+(2|W|-|X_2|)^+/4$ pairs. [Lemma 3](paper.tex#L117) applies the witness dimension method of [Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/8e733bbc3936d8374820cef069f4a1e4ca0ed49c/research/erdos-917-six-critical/PROOF.md). [Lemma 4](paper.tex#L158) uses an injection on the common neighbours of an internal edge, then sums level sets. The three available colours give the [full bound](paper.tex#L219) and [equation (4)](paper.tex#L273).
* [Lemmas 5 and 6](paper.tex#L288) start with triangle removal and the first injection of [ToskElCalcetin](https://erdosproblemaday.com/submission/j5vwu9), whose six-vertex method gives $8/25$. A second injection uses three-cycles. A crucial point is that the same cycle is fixed for all vertices of a given label. Corollary 7 discards two configurations at negligible cost.
* [Lemma 8](paper.tex#L451) groups the witnesses and controls the possible edges between groups. Check the forced colours, including the particular deletion for a special index. In the surplus estimate, the first injection may be chosen separately for each vertex and forced index. [The C++ check](checks/flowBCcheck.cpp) and [the Lean proof](formal/SignSound.lean) establish the final numerical claim of the lemma independently.
* [Sections 4 and 5](paper.pdf#page=8) combine these inequalities. Every block compares two extensions of the same root graph. The lookup indices are signed, and zero means the zero vector. Root and extension codes use lexicographic pairs. The graph words in the first verifier use increasing second endpoint, then increasing first endpoint.
* The edge term is $e(H)/42$ for a sample of seven vertices. Its expectation is $e(G)/(n(n-1))$. All the other terms have nonnegative lower limiting expectation, and the two discarded configurations have probability tending to zero.

Our earlier [bound below one third](https://erdosproblemaday.com/submission/j62bgp) used a different argument. The new proof does not depend on that submission.

[The correspondence table](CHECKING.md) matches every term in the certificate to its displayed inequality. It explains how the pivot and injection arguments of Lemma 8 lead to the group costs. Two extra checks compare the formulas with both evaluators.

## Reproduce the finite computations

Use Python 3.10 or later and a C++20 compiler with `__int128`, for example GCC on Ubuntu. No numerical package, graph catalogue or optimization solver is needed.

```sh
sha256sum --check SHA256SUMS
c++ -O3 -std=c++20 checks/flowBCcheck.cpp -o groups917
./groups917
python3 -IB checks/check.py
python3 -IB checks/alternate.py
python3 -IB checks/controls.py
```

| Check | Expected result |
| --- | --- |
| Groups | 6,899 types and 23,801,550 unordered pairs with repetition per table. All nonnegative, with 406 zeros for B and 423 for C |
| [Python standard library](checks/check.py) | 57 positive definite blocks, total dimension 886. Of 1,044 graph orbits, 986 are free of a five-clique and 985 are tested |
| [Rational LDL](checks/alternate.py) and [permutation sums](checks/sums.cpp) | 2,062,592 labelled graphs tested. 34,308 contain a five-clique and 252 are a join of an edge and a five-cycle |
| Both maxima | 478081446189/1562500000000, with slack 43553811/1562500000000 |
| [Failure tests](checks/controls.py) | 14 invalid tests rejected, including a rescaling by 1,000 that breaks the final inequality |

Python uses arbitrary precision for the primary certificate check. The group program has at most nine objects per group and all its scores fit in 32-bit signed integers. In the alternate program the input checker limits entries and weights to $10^{18}$, with at most 512 scalar terms of absolute unweighted value below 7,000 and 256 blocks. Even after multiplying by $7!$, 21 and 500, the sums fit in signed 128-bit integers. The accompanying data are much smaller.

To rebuild the article in a temporary directory, run `bash checks/build.sh` with Poppler and either Tectonic or a TeX Live installation with pdfLaTeX, the extra LaTeX packages and Latin Modern fonts. The workflow checks both the supplied and rebuilt PDFs.

## Lean proofs and reproduction

[The direct statement](formal/TriangleBound.lean#L12) needs only a finite symmetric loopless relation, the two colouring assumptions and a triangle. [The subset theorem](formal/Quarter.lean#L95) and [the signed inequality](formal/TriangleSign.lean#L39) use the bundled definitions in [Critical.lean](formal/Critical.lean). Natural subtraction implements positive parts.

| Files | Content |
| --- | --- |
| [Bridge](formal/Bridge.lean), [Critical](formal/Critical.lean) | Two nested nullspaces over the rationals, witnesses from colourings and the rectangle estimate |
| [Column](formal/Column.lean), [Layers](formal/Layers.lean), [Price](formal/Price.lean), [Half](formal/Half.lean) | Shared columns, scaled integer prices and the inequality with one independent set on each side |
| [Palette](formal/Palette.lean), [Stripes](formal/Stripes.lean), [Totals](formal/Totals.lean), [Quarter](formal/Quarter.lean) | Three colour classes, localization, overlap and the quarter coefficient |
| [TriangleSign](formal/TriangleSign.lean), [TriangleBound](formal/TriangleBound.lean) | Signed version and a direct public statement |
| [TriangleAudit](formal/TriangleAudit.lean), [verify](formal/verify.py) | 66 axiom reports, 13 positive statement checks and 41 altered conclusions rejected on their proof lines |

With Lean 4.36.0 available on the path, run from the root of a fresh checkout.

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}; $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
lake build TriangleAudit FourAudit
bash check.sh
bash check-four.sh
bash check-seven.sh
bash check-sign.sh
```

The checks include fresh kernel replays of `TriangleBound`, `FourBound`, `SevenGraph` and `SignGraph` with their dependencies. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Rejection of an altered statement tests the match to the intended statement. It does not show the altered statement is false.

The [four-clique guide](FOUR.md) lists the new reduction steps and their controls. The [Section 5 guide](SECTION5.md) documents how the certificate data are regenerated and checked against the original JSON, and how the limit follows from the numerical premises.

## Authorship and reuse

Javi Lopez directed the project. OpenAI Codex (GPT-6) was used extensively for the mathematical work, computation, formal proofs, writing and separate critical readings. No independent human verification is claimed.

The paper, explanatory text and original certificate data are under [CC BY 4.0](LICENSE-DATA). The original code is under [MIT](LICENSE).
