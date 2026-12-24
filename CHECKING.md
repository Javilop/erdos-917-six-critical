# From the graph inequalities to the seven-vertex certificate

This guide follows [the paper at 679c3c1](https://github.com/Javilop/erdos-917-six-critical/blob/679c3c157539def94182f7618f91a00150a9409d/paper.pdf) and [the certificate](checks/proof.json). The resulting upper bound is $153/500$. The conjectured $1/4$ remains open.

## What each entry adds to (9)

Positions in an ordering start at zero. In the paper's notation, $v_i=u_{i-1}$ for the root vertices. Define the residual of [Lemma 8, (7)](paper.tex#L451) by

$$
\Delta_I=\sum_{str} c^I_{str} q_{str}-u_I U-\sum_{str} b^I_{str} E_{str}.
$$

Write $J$ for the left side of [the signed triangle inequality (4)](paper.tex#L271). Each row below gives the **unweighted sum** for a fixed required root, with the other positions drawn with replacement outside the roots. In the four-clique rows also omit the exceptional set $C$ of Lemma 5. A failed root test gives zero.

| JSON entry | Function in [Lemma 9](paper.tex#L675) | Required root | Sum before multiplying by the weight |
| --- | --- | --- | --- |
| `["B",1,5565227298197]` | $F_{B,1}$ | $K_4$ | $m_1\Delta_B$ |
| `["B",3,2696474176165]` | $F_{B,3}$ | $K_4$ | $m_3\Delta_B$ |
| `["C",1,98632158560]` | $F_{C,1}$ | $K_4$ | $m_1\Delta_C$ |
| `["C",2,723288646160]` | $F_{C,2}$ | $K_4$ | $m_2\Delta_C$ |
| `["T",19684234910358]` | $T$ | $K_3$ | $e(Y_2,Y_1)J$ |
| Every `blocks[d] = [r,m,L,Q]` | $z(a)^\mathsf{T}Qz(b)$ | Ordered induced graph $m$ | $(\sum z)^\mathsf{T}Q(\sum z)$ over the two independent extensions, with weight one |

The last number in each `terms` entry multiplies its function. The sum of the five weighted functions and all 57 blocks is $A(u)$. In (9) the sum over all $7!$ orders is divided by $2D\cdot7!$, where `scale` is $D=10^{14}$. The separate term $e(H)/42$ has expectation $e(G)/(n(n-1))$.

## How the four-clique entries encode Lemma 8

In [the four-clique formula](paper.tex#L621), positions 4 and 5 give the **ordered** pair $z,w$. Their four-bit masks record missing root neighbours. The key `str` records the two mask sizes and the intersection size. Skip zero masks and $s>t$. Position 6 only selects a mask size $j$, hence the factor $m_j$. If $s=t$, both orientations count. The table below translates a single eligible pair into the value $c-\widetilde b\,\mathbf{1}_{zw\in E}$ in [check.py](checks/check.py#L81).

| Keys | Constant $c$ | Edge deduction $\widetilde b$ |
| --- | --- | --- |
| 121, 131, 141 | First table of Lemma 8 | $u_B=324$ or $u_C=2022$ |
| 221, 222, 231, 232, 242, 332, 333, 343 | First two tables | Column $b_{str}$ in the third table |
| 110, 111, 120, 130, 220, 444 | First two tables | Zero |

In the first row $S(z)=\{i\}$ is a proper subset of $S(w)$. Exactly these adjacent pairs contribute to $U=\sum_i e_i$, each once. They put the coefficient $u_I$ in the edge table. The prices $\lambda_s$ are used to **prove** (7). They are already accounted for when applying it.

### Why the group computation proves the required sign

1. [Lemma 6](paper.tex#L377) assigns each nonempty $M_2$ vertex to its chosen witness. A centre can receive at most one parent of each label $k$, and $k$ lies in its missing set $S$ outside the touched set $T$. The fixed three-cycle prevents two parents of the same label choosing one centre. Dropping parents with witnesses in $C$ costs $O(\lvert C\rvert n)$ in pair counts. Keep the original touches.
2. In [the pivot argument](paper.tex#L496), a centre at $j\notin S$ can use only indices in $S\setminus(T\cup\{k\in L:i(k)\ne j\})$. A singleton forces that index. Each group needs at most nine exclusions, so two groups fit within the twenty available choices. A common forced colour at a common pivot forbids adjacency. For a special index $k$, the ordinary pivot is $i(k)$ and the **particular** deletion used by its parent gives $k$ again at $f_k(i(k))$. These two pivots exclude a parent of label $k$ in a different group. For two special centres the fixed three-cycle takes one of their distinct ordinary pivots to the other.
3. [The first injection](paper.tex#L535) leaves at least $a_i-O(\lvert C\rvert)$ distinct contacts at $i$ with just one neighbour in $Y'_i$. With $a'_i=\min(a_i,\lvert B_i\rvert)$ and $\tau_i=\lvert B_i\rvert-a'_i$, this bounds $U$ by $\sum a'_i\tau_i$ up to $O((\lvert C\rvert+1)n)$. At a pivot forcing $z$ to $i$, at most nine choices interfere with the forcing. All other witnesses have the colour of $z$, giving (8) separately for each $z,i$. Assign actual $Y'_i$ vertices to any $a'_i$ contacts and a symbol $i$ to each remaining contact.
4. [The edge payment](paper.tex#L563) divides by two precisely for $s=t$, since both orders are charged. On allowed pairs the unpaid amount is $R=(b-P)^+$, and on forbidden pairs it is zero. Summing $P$ on edges is bounded by the surplus prices via (8). Thus it suffices to add $c-R$ on real pairs and subtract $u_I$ or $\lambda_s$ for the indicated real-vertex-to-symbol pairs. The [group program](checks/flowBCcheck.cpp) adds the two orders between **distinct groups**, allowing identical types. It finds every sum nonnegative. Pairs inside one group cost $O(n)$ in total because each group has at most nine objects.

Consequently $\Delta_I\ge -O((\lvert C\rvert+1)n)$. The extra factor $m_j$ costs at most $n$. Restoring $C$ in three positions and enforcing distinct vertices costs $O((\lvert C\rvert+1)n^2)$ in the sum. [Section 5](paper.tex#L751) then lets $n$ grow before sending $\eta$ to zero.

## Triangle and quadratic blocks

For [the triangle](paper.tex#L641) the three-bit masks record **neighbours**. Masks 6 and 5 mean $Y_1$ and $Y_2$. The gate `93 = 16*5 + 2*6 + 1` selects positions 5 and 6 in $Y_2,Y_1$ joined by an edge. On positions 3 and 4 the three summands give $1024M$, $-256D_1D_2$ and the square in (4). The triangle argument uses [Davis's counting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/8e733bbc3936d8374820cef069f4a1e4ca0ed49c/research/erdos-917-six-critical/PROOF.md#counting-lemma). [Lemma 3](paper.tex#L117) gives the rational nullspace proof.

For [each block](paper.tex#L657), use lexicographic pairs with the first bit least significant. Keep all $r$ roots and append either the first or the second group of $(7-r)/2$ further vertices. Omit root-root pairs from each extension code. A lookup value of zero gives the zero vector. Otherwise take the signed basis vector indexed by its absolute value, starting at **one**. Add all blocks with the same root mask. Their conditional expectations under independent sampling are nonnegative by positive definiteness.

<details>
<summary>All 57 blocks by root, using zero-based JSON indices and matrix dimensions in parentheses</summary>

| Root size $r$ | Mask $m$ | Index (dimension) |
| --- | --- | --- |
| 1 | 0 | 0 (20) |
| 3 | 0 | 21 (24) |
| 3 | 3 | 2 (48), 23 (24) |
| 3 | 4 | 1 (48), 22 (24) |
| 3 | 7 | 3 (26), 24 (24) |
| 5 | 17 | 25 (8), 26 (12) |
| 5 | 19 | 29 (8), 30 (8), 31 (12) |
| 5 | 151 | 39 (8), 40 (12) |
| 5 | 153 | 9 (20), 36 (12) |
| 5 | 155 | 11 (20), 41 (12) |
| 5 | 382 | 51 (12) |
| 5 | 481 | 13 (24), 43 (8) |
| 5 | 514 | 4 (12), 27 (12), 28 (12) |
| 5 | 529 | 6 (18), 33 (12) |
| 5 | 531 | 10 (12), 37 (8), 38 (12) |
| 5 | 621 | 45 (12) |
| 5 | 648 | 5 (20), 32 (12) |
| 5 | 665 | 44 (12) |
| 5 | 669 | 16 (20) |
| 5 | 680 | 8 (24), 35 (8) |
| 5 | 688 | 7 (24), 34 (8) |
| 5 | 696 | 12 (24), 42 (8) |
| 5 | 761 | 18 (20), 50 (12) |
| 5 | 969 | 15 (12), 47 (12), 48 (12) |
| 5 | 993 | 14 (24), 46 (8) |
| 5 | 1005 | 19 (18), 52 (8), 53 (12) |
| 5 | 1016 | 17 (16), 49 (8) |
| 5 | 1021 | 20 (12), 54 (8), 55 (8), 56 (12) |

</details>

## Reproduce the correspondence checks

From the repository root with Python 3.10+ and a C++20 compiler, run

```sh
python3 -IB checks/trace_terms.py
python3 -IB checks/trace_groups.py
```

[trace_terms.py](checks/trace_terms.py) reads the printed weights and coefficient tables. It tests each scalar separately in the published Python evaluator, including the gate, reversed sizes and zero masks. It checks every pair of extension codes in the 28 root tables against direct signed matrix entries. [trace_groups.py](checks/trace_groups.py) independently generates the 6,899 group multisets and compares all 40,804 ordered token costs per row with the C++ implementation. Only a temporary copy is instrumented.

These tests complement [the full finite checks](README.md#reproduce-the-finite-computations). In addition to Theorem 2 and (4), the [four-clique supplement](FOUR.md) proves the forcing and injection steps, the reduction to group costs and Corollary 7 in Lean. The [averaging supplement](SECTION5.md) derives the limiting bound from four explicit finite premises. The [statement for Mathlib graphs](formal/SevenGraph.lean#L137) gives the hypotheses in full. The finite computations remain separate from the kernel proofs.
