# Sequential mixed positive linear programming

Read Neal E. Young, [Nearly Linear-Time Approximation Schemes for Mixed
Packing/Covering and Facility-Location Linear Programs](https://arxiv.org/pdf/1407.3015#page=3),
Theorem 1(i), Algorithms 1 and 2, Lemmas 1–3, and the proofs of Lemmas
9, 1 and 2 in Appendix A. Use the paper and the expanded proof below.
Import Engine.WithEstimates. This trial requires the entire sequential
result. Neither a potential bound alone nor a periodic update routine
alone constitutes the result.

## Goal

Read sparse nonnegative rational matrices P and C with m rows together
and N positive entries. Both kinds of row are present. Omit empty
rows of P and empty columns, handle any empty row of C as infeasible.
Numbers may be given as natural numerators and positive denominators.
For a requested ε=1/k, k a positive integer, whenever a feasible x≥0
with Px≤1 and Cx≥1 exists, return an explicit nonnegative vector z with
Pz≤1+ε and Cz≥1. Include preprocessing, all maintenance, termination
and output with work O((N+m+n) log(2m) k²), independent of coefficient
width apart from input handling, on all three targets. No solution,
advice about updates, intermediate estimates, or oracle is an input.

## Method

Use internal error δ=1/(64k) and a threshold U of order log(2m)/δ²
at least ln(2m)/δ². Begin at zero. Packing prices are (1+δ) raised
to the row load. Covering prices are (1−δ) raised to the load and
zero after retirement at U. Set λ to the ratio of row counts.
Repeat full phases in column order. At each column compute its two
price sums with the current estimates. While the covering sum is
positive and the ratio of packing to covering sums is at most
(1+δ)² λ/(1−δ), increase this variable by the reciprocal of twice
the largest packing or active covering coefficient in the column.
Retire completed rows. Return x/U when all covering rows are retired.
At the end of a phase multiply λ by 1+δ.

During one run of a column estimate each current row load from below
with error at most one. Group nonzero entries of that column by the
least dyadic upper bound H, in decreasing order. Refresh a group
when the column increase since its last refresh reaches 1/(2H).
Visit eligible groups until the first ineligible one. At run end
flush the remaining changes. Maintain the two current column sums
by differences and remove retired rows using incidence lists.
The formula for prices describes ideal arithmetic. If replacing
prices or step lengths by finite approximations, account for their
errors and the cost of computing them. No unpriced exponentiation
or unbounded exact real primitive may be assumed.

## Proof to translate

With p,c the price vectors, feasibility implies that some column has
price ratio at most ∑p/∑c. Multiply the covering inequalities of any
feasible point by c/∑c and the packing inequalities by p/∑p and
exchange the summations. Thus λ≤∑p/∑c initially and after a phase.
The scores can only rise. A skipped column stays skipped. At run
boundaries the estimates are exact, and during a run unit load error
changes the ratio by at most (1+δ)/(1−δ). Thus each increment has
true ratio at most (1+4δ)λ. Use the convention that a row with
stale load just below the retirement cutoff is retained until its
next refresh. Prove the corresponding one-unit slack or use a
consistent shifted cutoff throughout.

Divide the log of total packing prices by log(1+δ) and that of total
covering prices by log(1−δ). For a load increment in [0,1], convexity
bounds the change in the former by the old mean increment times
δ/log(1+δ). The latter increases by at least the covering mean times
−δ/log(1−δ). Dropping completed rows only helps. The score inequality
bounds the packing mean by (1+4δ) times the covering mean. Telescope
up to just before the last increment. The second potential is then
at most U+1. The two initial offsets cost at most O(log m/δ).
Every packing load is below the first potential, and the last
increment adds at most one. Substituting U and δ gives the required
factor. These same bounds on prefixes bound the log of ∑p/∑c, so
there are O(U) phases. Each increment adds 1/2 to some load before
its cutoff, hence O(mU) increments in total.

For the group invariant, if a group was skipped, use the next larger
group's last refresh. At that refresh the smaller group was examined
and either reset or below its own trigger. Since then the larger group
has accumulated at most the reciprocal of its upper bound, at most
half the reciprocal for the smaller one. This inductively bounds
unrecorded load by one. An eligible refresh accounts for at least
1/4 actual load per updated entry. Total charges per entry are O(U).
Ineligible checks contribute constant time per increment and per
refreshed group. End flushes and column scans cost O(N) per phase.
Sorting and maintaining active maxima fit the same total. Combine
all these estimates, including arithmetic and the return step.
