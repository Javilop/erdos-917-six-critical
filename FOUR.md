# Four-clique proofs for Erdős problem 917

The paper proves a partial upper bound on the six-critical edge problem. This supplement concerns the four-clique arguments. [The direct Lean statement](formal/FourDirect.lean#L14) uses the finite relation, symmetry, looplessness, failure of five-colourability, five-colourability after each edge deletion, four roots and the two local conclusions of [Lemma 5](paper.tex#L288). [The uniform theorem](formal/FourBound.lean#L16) supplies the local conditions for almost all ordered four-cliques.

The finite input to the local inequality (7) is the numerical sign of the sum of two ordered costs, stated as [`Row.Sound`](formal/FourShape.lean#L91). Its variables are two four-index shapes. The [sign supplement](SIGN.md) proves it for both rows in Lean and gives [the local conclusions without the sign hypothesis](formal/SignBound.lean). The forcing, injections, contact counts, price estimates and construction of valid shapes hold independently of this input. The [C++ enumeration](checks/flowBCcheck.cpp) and [independent comparison](checks/trace_groups.py) supply external computational evidence for it. No result from those programs enters Lean as an axiom.

## From the graph to the three exclusions

Root indices are `Fin 4`, numbered from zero. The exceptional set `C` includes the roots. All missing sets and all contacts use the original graph. In particular removing a parent from the grouping never removes another vertex's contact.

| Passage in the paper | What the Lean proofs establish |
| --- | --- |
| [Local palette](paper.tex#L332) | [`palette` and `available`](formal/FourClique.lean) show that the extra common neighbour sees four distinct colours. The other endpoint in the neighbourhood of the pivot must use a missing root colour. Avoiding one chosen singleton for each touch forces this colour outside the touch set. This yields `short`, `nonzero` and independence of each singleton class. |
| [First injection](paper.tex#L361) | [`witness_unique`](formal/FourClique.lean) and [`first_witness`, `first_injection`](formal/FourSurplus.lean#L36) give an actual witness with singleton neighbourhood $\{x\}$ in $Y'_i$. The map is injective for every fixed pivot distinct from $i$, including witnesses in $C$. |
| [Second injection](paper.tex#L377) | [`FourParents`](formal/FourParents.lean) fixes one three-cycle per label, proves independence of equal labels and chooses the witness using the parent's own deletion. If two parents of label $k$ choose one witness, `blocked` forces each contact to be the cyclic successor of the other. The three-cycle forbids this. [`second_injection`](formal/FourParents.lean#L153) also covers witnesses in $C$. At most $4\lvert C\rvert$ parents are dropped. |
| [Groups](paper.tex#L484) | [`FourGroups`](formal/FourGroups.lean) proves that a retained parent has exactly one centre. Its label lies in $S\setminus T$ there. A group has at most five large vertices, at most four contact slots and at most nine exclusions. The twenty available endpoints suffice to avoid two groups simultaneously. |
| [Ordinary forcing](paper.tex#L496) | [`centre_palette`, `nonempty_R` and `forced_colour`](formal/FourForce.lean) derive the stated mask $R(j)$ and prove that every permitted deletion gives the claimed singleton colour. [`common_pivot`](formal/FourForce.lean#L97) proves the first exclusion. |
| [Special indices](paper.tex#L516) | [`ordinary` and `particular`](formal/FourForce.lean#L103) use the ordinary pivot $i(k)$ and the particular deletion at $f_k(i(k))$. The latter may be in the centre's own missing set. Its endpoint belongs to the first group and to no singleton class, so it avoids all exclusions of the other group. [`special_parent` and `special_centres`](formal/FourForce.lean#L126) prove the two other exclusions. |

## Counting contacts and paying for edges

Write $n=\lvert V\rvert$ and $c=\lvert C\rvert$. In [`first_budget`](formal/FourSurplus.lean#L61) at most $c$ witnesses lie in $C$ and at most $4c$ are dropped parents. Therefore at least $a_i-5c$ surviving contacts have a unique neighbour in $Y'_i$. For a vertex forced to $i$, choose a pivot giving that conclusion and apply the injection at this pivot. At most nine domain vertices interfere. Each remaining selected witness has the forced colour, so it cannot be adjacent to that vertex. The resulting finite versions of [the surplus estimates](paper.tex#L535) are

$$
\lvert N(z)\cap B_i\rvert \le \tau_i+5c+9,\qquad
U\le\sum_i a'_i\tau_i+(36c+4)n.
$$

[`FourSeats`](formal/FourSeats.lean) constructs the assignment for any choice of $a'_i$ slots at each label and counts the remaining symbols with multiplicity. There are at most $20c$ unassigned singletons. Including the dropped parents, at most $24c$ vertices outside $C$ are absent.

[`FourPayment`](formal/FourPayment.lean#L76) proves the symmetric two-order charge bound before summing over vertices. The denominator is two exactly for equal mask sizes. Natural division implements the integer checker. Rounding the price down could only increase the positive-part residual. For prices at most 2022 the surplus error is at most $2022\cdot4(5c+9)n$.

## The finite premise and equation (7)

[`Shape.Valid`](formal/FourShape.lean) permits a centre mask $S$ of size at least two, a subset $T$ of touched labels, no touches at size two, and a subset $L$ of untouched labels in $S$ carrying parents. The parent of label $k$ touches one $i(k)\ne k$. Unused coordinates have default $i(k)=k$. Every required $R(j)$ is nonempty. Each index can have any surplus multiplicity from zero through its contact count. [`node_valid`](formal/FourEncoding.lean#L111) constructs such a shape from the graph. The same file proves equality of the masks, forces, special indices, forbidden tests and residuals under this encoding.

[`Shape.bill`](formal/FourShape.lean#L81) adds the ordered $c_{str}$ terms on real masks, then subtracts the residuals, the singleton-to-symbol costs and the large-vertex-to-symbol costs. [`FourAggregate`](formal/FourAggregate.lean) sums both orders for every pair, including a second copy of the same type. [`FourScore`](formal/FourScore.lean) charges within-group edges separately, restores omitted pairs, and obtains

$$
\sum_{str} c_{str}q_{str} - uU - \sum_{str} b_{str}E_{str}
\ge -(270480c+90990)n.
$$

The omitted-pair cost is at most $2\cdot24c\cdot3276n$. The other costs are bounded by $2022(5+4(5c+9)+36c+4)n$. The original pair sum includes the diagonal and allows both orders at equal sizes. [`edge_U` and `delta_eq`](formal/FourRows.lean#L187) prove that placing $u$ on exactly the edge keys 121, 131 and 141 reproduces $uU$ with no change to the domain.

## Why the local hypotheses are available

[`FourMatching`](formal/FourMatching.lean) takes a maximum matching between **two copies** of each neighbourhood on pairs with just one common neighbour in the fixed face. A vertex may occur on both sides. Taking their union still costs at most two endpoints per matched pair. Allowing a repeated endpoint in the two copies also works. Any uncovered bad pair could be added, contradicting maximality.

[`FourRemoval`](formal/FourRemoval.lean) proves edge disjointness and absence of accidental triangles in the associated tripartite graph. Mathlib's triangle removal theorem makes the total size of the matchings $o(n^2)$ uniformly in the chosen three roots. [`FourPositions`](formal/FourPositions.lean) bounds bad roots at each position. The low-degree bound counts just one chosen neighbour and leaves two other positions unrestricted. [`typical`](formal/FourTypical.lean#L113) obtains at most $24\eta n^4$ exceptional ordered roots for sufficiently large $n$, with $\lvert C\rvert\le4\eta n+4$ and at least twenty eligible choices per position.

For [Corollary 7](paper.tex#L423), [`ban_join`](formal/FourBan.lean#L66) handles extra edges directly. The two outer cycle vertices must have singleton missing masks. The middle vertex then touches every missing position, contradicting `short`. With at most $e$ bad anchors and at most $b$ excluded vertices per good anchor, the two labelled counts are bounded by $en+bn^4$ and $en^3+3bn^6$. [`FourSparse`](formal/FourSparse.lean) gives the uniform epsilon implication, and [`corollary_seven`](formal/FourTypical.lean#L132) discharges its hypothesis. The resulting $o(n^5)$ and $o(n^7)$ bounds allow even non-injective edge-preserving maps.

## Reproduction and scope

With the repository's Lean 4.36.0 and pinned Mathlib, run from the repository root.

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Bridge.lean Critical.lean Four*.lean | sort -u)
lake build FourAudit
bash check-four.sh
```

[`check_rows.py`](formal/check_rows.py) checks 110 Lean lookups against the printed tables, including the combined edge coefficients. [`FourAudit`](formal/FourAudit.lean) and [`check_four.py`](formal/check_four.py) check all 230 new theorem proofs and 34 independent signatures for standard axioms only. They require 53 altered statements to fail on the original proof lines with a type mismatch. Such a failure checks the statement match. It does not establish that the altered proposition is false. [`check-four.sh`](formal/check-four.sh) also performs a fresh kernel replay of `FourBound` with its imports.

This supplement covers the four-clique reduction and its local prerequisites. The auxiliary aggregate inequalities for $D,P$ and the weighted variant in [Lemma 6](paper.tex#L351) are not used in that reduction. The [sign supplement](SIGN.md) completes the local proof and [its graph interface](formal/SignGraph.lean) leaves two explicit finite inputs for the global bound. In particular, the conjectured global coefficient $1/4$ remains open.

The local palette and first witness argument follow the work of [ToskElCalcetin](https://erdosproblemaday.com/submission/j5vwu9) cited in the paper. The second injection and grouping are from Javi Lopez's [paper](paper.pdf). The formalization uses the existing [critical graph model](formal/Critical.lean) and the Mathlib [tripartite construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Triangle/Tripartite.lean) and [triangle removal theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Triangle/Removal.lean). OpenAI Codex (GPT-6) assisted with the proofs and checks under Javi Lopez's direction.
