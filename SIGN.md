# Lean certificates for the two group inequalities

[SignSound](formal/SignSound.lean) proves `Erdos917.Critical.Row.sound (r : Row) : r.Sound` for both rows of [Lemma 8](paper.tex#L582). This discharges the finite hypothesis of the [four-clique reduction](FOUR.md). Given **any** two valid shapes, including two copies of the same shape, Lean proves

$$
0\le \operatorname{bill}_r(A,B)+\operatorname{bill}_r(B,A).
$$

[SignBound](formal/SignBound.lean) applies this proof to the original graph. `direct_four_checked` assumes the six-critical relation, the four roots, the exceptional set and the local conditions of Lemma 5. `local_uniform_checked` supplies such local conditions outside a uniformly small set of ordered cliques. Both give the finite lower bound $-(270480 |C|+90990)n$ for each row.

[SignGraph](formal/SignGraph.lean) applies both row proofs to the [seven-vertex argument](SECTION5.md). **Two finite conditions remain explicit in Lean** for the global bound. The first is a positive rational $LDL^{\mathsf T}$ factorization of each of the 57 matrices. The second is the integer inequality on all admissible seven-vertex words at the stated threshold. The [external checks](CHECKING.md) address these conditions separately.

| Endpoint | Integer threshold | Conclusion |
| --- | --- | --- |
| `graph_limsup_checked` | $153/500$ | The limsup for six-edge-critical Mathlib graphs is at most $153/500$. |
| `strict_limsup_checked` | $153/500$ | The same bound holds with vertex criticality required as well. |
| `data_maximum_checked` | $478081446189/1562500000000$ | The sharper limsup for $f_6$ and the eventual strict inequality $500f_6(n)<153n^2$. |
| `graph_maximum_checked` | $478081446189/1562500000000$ | The sharper limsup for Mathlib graphs and $500\lvert E(H)\rvert<153n^2$ for every six-edge-critical graph at every sufficiently large order. |

These are upper bounds for Erdős problem 917. They do not determine the extremal density.

## From shapes to nine positions

The formal target is [`Row.Sound`](formal/FourShape.lean). [SignAtoms](formal/SignAtoms.lean) writes the [three rules of the paper](paper.tex#L588) as the integer gain of an ordered pair of tokens. A token is a large vertex, a singleton, a surplus symbol or a blank of zero gain. A large vertex carries its missing and touched sets, parent and special indices, the set $F$, and the forced indices at each pivot. The lemma `clash_iff` identifies the three exclusions. `bill_expansion` includes the full multiplicities and the residual computed by natural division.

Each group has a centre, up to four parents and up to four contacts. [SignPadding](formal/SignPadding.lean) gives each its own position. One bit per contact marks a surplus symbol. For index $i$, `slot_count` proves that the number of available positions is the original contact count. The lemma `completion` chooses the prescribed number of them independently at each index, even when several distinct parents touch that index. The lemma `pad_bill` proves the exact sum over all nine by nine positions.

[SignRadix](formal/SignRadix.lean) encodes the centre and parents in four radix-six digits. At position $k$, digit 0 means absent, digit 1 means unused, and digit $2+i$ records a contact at $i$. When $i=k$ this contact belongs to the centre. Otherwise it belongs to a parent of label $k$. The theorem `header_eq` recovers the input shape with surplus counts reset to zero, which leaves all nine positions for any fixed completion unchanged.

[SignHeaders](formal/SignHeaders.lean) computes $R(j)$, forced sets, ordinary and special masks from that description. [SignCoverage](formal/SignCoverage.lean) proves that every valid shape passes the eligibility test and that all thirteen fields of a checked record give the correct tokens. The thirteen fields are the centre, four possible parents and the ordinary and surplus alternatives at each of four contacts. [SignCatalogue](formal/SignCatalogue.lean) checks every record by kernel reduction. Unused and invalid choices may repeat a group or contain blanks. The proof needs coverage, so it avoids any premise about uniqueness, orbit counts or symmetry reduction.

## Integer arithmetic in the kernel

[SignKernel](formal/SignKernel.lean) uses ordinary unbounded natural numbers. The [witness file](formal/SignData.lean) contains packed columns, a token inventory and two fee matrices. [The generator](formal/emit_sign.py) is a convenience for producing these constants. Lean independently checks their mathematical content.

* Each token identifier is a byte. A 40-bit record stores six four-bit fields and four four-bit pivot masks. [SignCells](formal/SignCells.lean) proves that the integer formula on these records equals the ordered gain for the original tokens.
* Each fee is the sum of the two ordered gains plus $8192$. [SignMatrix](formal/SignMatrix.lean) states the equality for all $256^2$ identifier pairs, including padding. [SignTableB](formal/SignTableB.lean) and [SignTableC](formal/SignTableC.lean) check every entry against the row functions in [FourRows](formal/FourRows.lean). Only the low 15 bits of each 16-bit field enter a sum.
* Each packed result has $6^4=1296$ digits in base $2^{22}$. For a fixed right completion one digit represents one right group. [SignLanes](formal/SignLanes.lean) proves that the bit operations count exact byte matches and that a sum or scalar product below the digit bound cannot carry into the next digit. [SignSums](formal/SignSums.lean) bounds every intermediate sum. One left position contributes at most $9\cdot32767$. The nine-position total is at most $81\cdot32767=2654127$.
* To test a digit $z$, add $2^{21}-81\cdot8192=1433600$ and inspect bit 21. Even at the upper bound the result is below $2^{22}$. The bit is set precisely when $z\ge81\cdot8192$. [SignScalar](formal/SignScalar.lean) extracts this lower bound for arbitrary left and right groups from a successful packed check.
* [SignPassB](formal/SignPassB.lean) and [SignPassC](formal/SignPassC.lean) use `decide +kernel` once per right completion. Every pass covers all 1296 left headers with all 16 left completions, against all 1296 right headers. This represents $20736^2$ ordered pairs per row with padding and repetitions. The paper's [C++ enumeration](checks/flowBCcheck.cpp) instead counts 6,899 distinct groups and records the number of equalities among unordered pairs.
* [SignSemantic](formal/SignSemantic.lean) subtracts the $81$ copies of the bias and transposes the reversed gain sum. Its theorem `sweep_sound` takes just the three mathematical checks of coverage, exact fees and the packed signs. [SignSound](formal/SignSound.lean) supplies all three.

## Reproduce the proofs

Use the repository's [Lean 4.36.0 toolchain](formal/lean-toolchain), [Mathlib lock](formal/lake-manifest.json) and Python 3.10 or later. Run from the repository root.

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}; $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
bash check-sign.sh
```

[check-sign.sh](formal/check-sign.sh) builds `TriangleSign` and `FourBound`, compares the printed row coefficients, regenerates the data and verifies the recovered seven-vertex certificate against its digest. It builds the 17 Section 5 modules and the 22 sign and test modules serially in a fresh directory, checks all axiom reports and runs `leanchecker -v --fresh SignGraph`. The logs are in `formal/logs/sign-*.txt`. With `--prebuilt` the script reads the two prerequisites from `LEAN_PATH` and still rebuilds all 39 modules. The kernel passes use a single Lean thread and can take several minutes.

[SignTests](formal/SignTests.lean) checks ten outcomes including a swapped row, two changed fees, a missing parent, a replaced surplus symbol, a corrupted pivot, the threshold itself, a one-unit shortfall at each end of the packed number and a zero price table. [check_sign.py](formal/check_sign.py) checks 198 theorem reports and 14 [independent signatures](formal/SignAudit.lean) against the axiom list `propext`, `Classical.choice` and `Quot.sound`. All 35 altered signatures must fail with a type mismatch on the original proof line. These failures test the fit of each proof to its statement and make no claim that every altered statement is false.

Javi Lopez's [paper](paper.pdf), [group checker](checks/flowBCcheck.cpp) and [certificate](checks/proof.json) provide the inequalities and numerical data. The [four-clique](FOUR.md) and [seven-vertex](SECTION5.md) supplements give the preceding arguments and credits, including ToskElCalcetin and Davis. OpenAI Codex (GPT-6) developed this Lean implementation, its packed integer certificates and the accompanying checks under Javi Lopez's direction. No independent human verification is claimed.
