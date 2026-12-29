# Rounding a fractional cover by repeated maximum gain

Read [Michael Dinitz, Approximation Algorithms, lecture 4, Theorem
4.1.1](https://www.cs.jhu.edu/~mdinitz/classes/ApproxAlgorithms/Spring2015/notes/lec4.pdf#page=1).
The argument below extends the averaging step to a fractional witness.
It uses integer halving in place of exponentials and records a multiset
of choices of a fixed length.

## Claim

For positive m,n,k the input is m−1, n−1, k−1 and a flat row-major
natural matrix A of size m by n. Assume every entry is at most one.
Suppose there exists a nonnegative rational vector x on the n columns
with total at most k and Ax ≥ 1 coordinatewise. This is a promise,
so x need never be computed. Return a vector of natural counts c
on the columns such that Ac ≥ 1 and the sum of c is exactly
T=k(⌊log₂ m⌋+1). Give an all-input time bound O((T+1)(m+1)(n+1))
on all three targets.

## Algorithm and proof

Initialize every count to zero and every residual wᵢ to one. Repeat T
times. Choose a column j maximizing gⱼ=∑ᵢ wᵢ Aᵢⱼ. Increment its count
and replace each residual by wᵢ−Aᵢⱼ with subtraction truncated at zero.
Keep taking steps even after coverage, when all scores vanish.

Residuals always lie in {0,1} since they only decrease. Let V be their
total. For each row, the decrease is wᵢ Aᵢⱼ, as one sees by considering
the two possible values of Aᵢⱼ. Thus the total decreases by gⱼ.
Multiply Ax ≥ 1 by the residuals and sum. Exchanging sums gives
V ≤ ∑ₗ xₗ gₗ ≤ k gⱼ because the chosen score is largest. This implies
V+kV' ≤ kV at each step.

Over k consecutive steps the total never rises. Each step decreases
it by at least the final total divided by k. Therefore each block
halves the total, so after ⌊log₂ m⌋+1 blocks it is zero by integrality.
Every final residual vanishes. The counts give the histogram of all T
chosen columns and hence total T. Repeated truncated subtraction in
a row yields one minus the dot product of that row with the histogram,
again truncated at zero. Thus each row product is at least one.

Initialize and update vectors by their entries. The maximization visits
n columns, summing m entries each. Computing all scores and updating
both vectors once costs O((m+1)(n+1)) per round. This gives the stated
time even on inputs violating the promise.
