# Thresholding a fractional assignment

There are `n > 0` labels and `m` objects. The entry at `(i,j)` is a
natural number in units of `1/D` for a common positive denominator `D`.
Positive entries must be allowed, and the sum at any object is at most
`K D`. Each member of an arbitrary family of sets has scores totaling
at least `D` across the labels. Its score for a label is at most the
entry for that label at every object in the set.

Build the entire binary table by retaining entries at least `D/n`.
Prove the exact rule, shape, allowed support, a single retained label
common to every object in each member of the family, and at most `n K`
retained labels per object. Derive the bound `O(n m + n + 1)` for
constructing the table on all three models. This exercise takes the
fractional data as input. It does not compute that assignment.

| Original | Submit | Transfer | Check | First outcome |
| --- | ---: | ---: | ---: | --- |
| [01](../logs/BasicLabels01/first.lean.txt) | 80 | 77 | 5 | Passed |
| [02](../logs/BasicLabels02/first.lean.txt) | 83 | 67 | 5 | Passed |

Times are seconds. The authors worked independently without feedback.
Each used `Rectangle.tabulate` for the output, `FiniteSum.exists_large`
on the scores of a set, and `FiniteSum.charge_filter` on the entries at
one object. Those lemmas are ordinary facts about a finite sum. The
choice of threshold, witnesses and charge belongs to the submission.
