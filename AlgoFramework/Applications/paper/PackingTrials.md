# Normalized nonnegative packing

The author receives the mathematical input, the iteration and a written
argument. The author has access only to [finite histories](../../Engine/ANALYSIS.md)
and [estimates](../../Engine/ESTIMATES.md). The checked draft must import
`Engine.BasicAnalysis` alone. The author has no access to a solver,
a previous proof or a Lean feedback loop. This measures translation of
a supplied argument. It does not measure independent algorithm discovery.

## The problem and argument

Let $A$ be an $m$ by $n$ matrix of natural numbers bounded by $B$.
The dimensions, $s$ and $B$ are positive. Every column has sum at
least $s$. Maximize $\sum_j y_j$ over nonnegative rational vectors
satisfying $Ay \leq s$ in every row.

1. Initialize the row weights and column counts to zero. In each of
   $T=m B^2$ rounds choose a column minimizing its weighted sum.
2. Let $b$ be its weighted mean rounded up, zero for all-zero weights.
   Search up to $B$. Increment the chosen count and update each weight
   by $w_i \gets \max(0,w_i+A_{ij}-b)$.
3. Return the counts $c$ and $d=\max_i(Ac)_i$. Prove the count list
   has length $n$, $d>0$, and $s c/d$ is feasible. From draft 06
   onward the author returns a finite function of length $n$. The
   compiler proves the corresponding list has exactly this length. Bound the work on
   **all** inputs by $O((T+1)((m+1)(n+1)+B))$ on all three targets.

For a competitor of value $V$, summing the rows gives $V\leq m$.
Counts have total $T$, so $d>0$. A quadratic potential bounds each row
load by the sum of the fees plus $T$. By minimality and exchanging sums,
the chosen weighted sum times $V$ is at most the total weight times
$s$. Thus $bV\leq s+V$. Sum this for a heaviest row to conclude
$dV\leq T(s+2V)$. Normalize to get
$V\leq (1+2m/s)\sum_j s c_j/d$.

This is a polynomial bound in the matrix dimensions and numerical
entry bound. The dependence on the entry bound is quadratic in the
round count. Width independence and near-linear work are stronger goals.

## Independent submissions

The timer starts at dispatch. The second time is spent transferring
a read-only response to the checker. The last time is Lean verification.

| Draft | Author | Transfer | Check | Result |
|---|---:|---:|---:|---|
| [01](../logs/BasicPacking01/first.lean.txt) | 127 s | 76 s | 1 s | [Failed](../logs/BasicPacking01/output) while canceling a positive factor. |
| [02](../logs/BasicPacking02/first.lean.txt) | 110 s | 88 s | 2 s | Mathematical proof passed. [Deployment failed](../logs/BasicPacking02/output) with an undefined time bound and two uses of the same input. |
| [03](../logs/interrupted/BasicPacking03-start) | — | — | — | Automatic approval review blocked the author's submission. Excluded from timed results. |
| [04](../logs/BasicPacking04/first.lean.txt) | 116 s | 63 s | 6 s | [Failed](../logs/BasicPacking04/output) when the expected field type was propagated back to a vector of naturals. |
| [05](../logs/BasicPacking05/first.lean.txt) | 153 s | 61 s | 1 s | [Failed](../logs/BasicPacking05/output) by introducing the same premise twice. |
| [06](../logs/BasicPacking06/first.lean.txt) | 92 s | 58 s | 40 s | [Passed](../logs/BasicPacking06/output) including the output representation, unrestricted running time and correctness on promised inputs. |

The first draft used the index, rounding, centered-sum and counting
interfaces correctly. The missing lemma was `mul_le_mul_left₀`. A
separate diagnostic replaced the single line
`apply (mul_le_mul_left₀ hs).mp` with `apply le_of_mul_le_mul_left _ hs`.
That checked the entire proof on all three targets in 37 seconds. The
original submission remains a failure. The two most verbose subproofs
specialize the same row and column comparison to constant weights.
The updated estimates guide includes this specialization and its
positive-denominator and cardinality consequences.

The second author used the new lemmas and proved the full rational
comparison. The deployment request named an undefined function `time`.
Separately, two uses of a named projection hid the common iteration
from the planner. It attempted to copy the table. With the new sharing
rule and a definition of `time` giving the requested bound, the second
proof checked on all three targets in 38 seconds. This diagnostic is
excluded from the success count.

The third author returned the source in chat after automatic review
rejected the archive write. The mathematical proof and the three
requested theorems checked separately in memory with the usual checker
imports and options. There is no archived submission for this attempt.

The fourth submission cast a finite sum and an inner product to the
rationals. The elaborator instead tried to apply both operations to
rational vectors and exhausted its work limit. These reductions now
infer the scalar type from their inputs first. A named scalar consumer
also hid its use of the final state. The compiler can now share an
iteration with a consumer by proving the observation equation at the
actual endpoint. The unedited fourth submission passed all three
targets on replay and is retained for compatibility.

The fifth author introduced the promises at the beginning of the proof.
After proving the estimates they tried to unfold the original implication
and introduce the promises again. Replacing those two lines with just
`unfold result` sufficed for a separate diagnostic on all three models in
38 seconds. A second diagnostic kept the result as a finite function
paired with a scalar, with the promise as a theorem parameter. The
inferred statement checked in 38 seconds as well. Neither diagnostic is
scored as a success. The author time includes any delay before the
response was received.
