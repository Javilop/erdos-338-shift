# Sparse translates and the restricted order

[Paper](https://github.com/Javilop/erdos-338-restricted-order/blob/166a19a1adab02eace4f1ba7e9d4a89fefbd63ba/papers/shift.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Comparison](comparator.json) · [Provenance](formalization.yaml)

A basis has ordinary order three if every sufficiently large integer is a sum
of at most three members and two do not suffice. The restricted order requires
distinct summands. Erdős and Graham asked for conditions on the elements
that characterize equality in [Remark 3(iii)](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6).
This project studies that question on a specified family. The general
four-vertex criterion is [earlier work](https://github.com/Javilop/erdos-338-four-vertices/tree/5a1edd19aab3d5b55ac322af283bd3b67895eebc).
The adequacy of the general answer remains a question of mathematical judgment.

## What the counts measure

Read two sets of positive indices from the basis A. An index n belongs to P
if 120n is missing, and to Q if 120n+3 is missing. Write D for all sums of two
different members of Q. At the explicit first slot pⱼ of a cell count earlier
first slots pᵢ in P for which pᵢ+pⱼ belongs to D. Denote the count by cⱼ.
The definitions in the first half of [Challenge.lean](Challenge.lean) specify
the digit positions, the translates, and the freedom to enlarge Q while
preserving D. The parameters encoding the interval endpoints and the marked
cells are absent from the count.

Each cell has an interval. Two different cells are in contact if one
interval ends where the other begins. A cell is **clear** if it has no
contact with any earlier cell. Leaving a cell unmarked does not make it
clear. For example, consecutive intervals [i, i+1] meet even if there
are no marks.

A challenge gives distinct nonnegative labels. An admissible vertex is a sum
of at most three distinct members of A. Two vertices are adjacent when their
sum equals the sum of two different input labels. The requested output is
four numerical vertices joined by all six edges.

## What is compared

The eight theorems below are in `Erdos338.Four.Pair.Shift`.

| Declaration | Result |
| --- | --- |
| `translates` | With arbitrarily late cells clear of earlier contacts, the restricted order is three exactly when the counts have finite lower limit. Otherwise it is four. A single active count at most r forces a clique on any 2r+9 labels below 120pⱼ+14, even without the clear-cell hypothesis. |
| `periodic_test` | On the comb with known period T from the starting cell N, find N in the first column and test whether the count at 2(N+T) vanishes. At every N both outcomes occur even at period one. |
| `four_queries` | Given P, D and the labels, if counts at most r recur arbitrarily late, a decision tree of depth at most four returns a clique on 2r+9 labels. Each branch tests membership of one integer in A. |
| `three_fail` | Assume there are arbitrarily late clear cells. For the unmarked core there are then arbitrarily late collision inputs where three queries cannot guarantee a common answer at every leaf, for any chosen number of labels. |
| `no_bound` | Assume there are arbitrarily late clear cells and every sufficiently late cell is unmarked. Any proposed bound B stable on a finite membership prefix of the hub fails on some completion of restricted order three with the same observed sets. At least B+1 missing collision totals lie beyond B. A search terminating at the hub reads finitely many bits and has this stability. |
| `negative_prefix` | A basis of restricted order four can agree with the unmarked example on any specified finite prefix and still have a late column of count zero. |
| `nine_labels` | At level zero, nine labels always suffice and eight may fail even when each input label has a repeated-summand representation. |
| `cover_exists` | For every set and every budget, a uniform win on m collision labels implies a cover of failed collision totals by fewer than m intervals [s,4s]. |

The existence of a cover for each completion is consistent with the
impossibility of choosing a bound from the observations and finitely many
membership tests. The proof in [Moves.lean](Moves.lean) keeps candidate
rows available, reflects a quartet or selects an endpoint of a missing
sum. The proof of positivity in [SparseOrder.lean](SparseOrder.lean)
precedes the obstruction arguments. The paper also gives an alternative
counting proof grouping failures, and written proofs of general sharpness,
the exact threshold formula and the colouring argument. Those additional
claims are outside this comparison.

## Reproduction

Use Lean 4.36.0 and the committed Lake manifest. The build downloads the
pinned dependencies. The CI workflow lists the Mathlib cache targets for a
smaller download.

```sh
sha256sum --strict -c SHA256SUMS
python3 -B verify.py --sources
lake exe cache get
lake build Challenge Solution AuditShift
lake env python3 -B verify.py
lake env leanchecker --fresh -v AuditShift
```

Challenge imports only Mathlib and contains one proof placeholder per target.
Solution imports the proof modules independently. The 120 axiom reports cover
the eight targets and 112 supporting results. The only permitted axioms are
`propext`, `Quot.sound` and `Classical.choice`. The manual Palomar preflight
compares the two modules and runs independent kernel checks. A successful
mechanical check does not imply editorial approval or registration.

## Sources and credit

Javi Lopez coordinated this project with support from Magnific. OpenAI Codex
(Astra) developed the mathematical proofs, Lean formalization and text. A
question from an Erdős Problem a Day reviewer motivated the distinction between
finding a clique and locating the failures.

This repository ports the [source implementation](https://github.com/Javilop/erdos-338-restricted-order/tree/166a19a1adab02eace4f1ba7e9d4a89fefbd63ba).
The earlier [pair-sum development](https://github.com/Javilop/erdos-338-pairs/tree/902394296b2488f3ad0be7d4f664bacda8932958)
provides the column construction and ordinary-order lemmas. The new family
uses a shift graph to control which cells can simultaneously hide failures.
The order definitions follow Formal Conjectures and the implementation uses
Rahim Iqbal’s definitions. See [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml)
for the precise revisions. The code is licensed under [Apache 2.0](LICENSE).
