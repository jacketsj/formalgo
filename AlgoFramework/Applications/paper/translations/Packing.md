# Near-linear fractional packing LP solver

Read Koufogiannakis and Young, [A Nearly Linear-Time PTAS for Explicit
Fractional Packing and Covering Linear Programs](https://arxiv.org/pdf/0801.1987),
Figure 1, Lemmas 2–7, Theorems 1–3 and the stopped tail bound in the
appendix. Translate the complete solver including data maintenance.
Use the accuracy requested by the caller. The paper uses its epsilon
as an internal parameter.

## Required theorem

Input a sparse nonnegative rational r by c matrix M, with N positive
entries and r,c positive. Specify every entry by its row, column and
value once. Permit zero rows. Each column has a positive entry, the
bounded case. Given rational 0 < ε ≤ 1, return an explicit vector x
satisfying

    x ≥ 0, Mx ≤ 1,
    ∀ z ≥ 0, Mz ≤ 1 → sum z ≤ (1+ε) sum x.

This is general fractional packing in normalized coordinates. To
maximize w·x subject to Ax ≤ b with positive b,w, set Mᵢⱼ =
Aᵢⱼ/(bᵢwⱼ) and divide each returned coordinate by wⱼ.

Prove success probability at least 1 − 1/(2rc) and near-linear work
on all three targets. Aim for O(N + (r+c) log(2rc)/ε²) operations
as in Theorem 3. Explicit polylogarithmic overhead for sorting, trees,
finite precision and sampling is allowed in the near-linear bound.
State and prove the bound including those factors. Charge input
encoding, initialization, updates, random bits, normalization and
output. No polynomial dependence on coefficient magnitudes, extra
dimension factor, dense storage scan or full scan per increment.
Use independent random bits or uniform finite draws with their costs.
Supply no adaptive samples, optimum, certificate or free oracle as input.

## Algorithm

Use k = ceil(1/ε), δ = 1/(32k), T = 16(32k)² ceil(log₂(2rc)).
Begin with zero packing and covering vectors u,v and zero counters
y,z on rows and columns respectively. Keep columns with zⱼ < T
active. Use prices pᵢ=(1+δ)^yᵢ, qⱼ=(1−δ)^zⱼ on active columns and
qⱼ=0 elsewhere. Write Aᵢ for the maximum active entry in row i
(zero when empty) and Bⱼ for the maximum in column j.

While all yᵢ < T and some column is active, sample a pair (i,j)
proportionally to pᵢ qⱼ (Aᵢ+Bⱼ). Add d=1/(Aᵢ+Bⱼ) to both uⱼ and vᵢ.
With one fresh uniform threshold in (0,1], increment yₕ if Mₕⱼ d
reaches the threshold and increment zₗ if l is active and Mᵢₗ d
reaches it. Use the old active set throughout the round. Retire columns
reaching T. Cap at L=16(r+c)T rounds and treat exhaustion without
termination as failure. Normalize u by maxᵢ(Mu)ᵢ. Return zero on
failure or zero denominator.

Implement the pair law by mixing the two product distributions having
unnormalized masses (pA,q) and (p,qB) with mixing weights equal to
their total masses. Zero mass branches are skipped. Keep the four
weight trees and totals updated at changed leaves. For each row and
column build descending incidence lists. Scan the two relevant prefixes
including the first failed test. Unlink every entry of a retired column
from its row list once and update affected row maxima. Each counter
changes at most T times. Charge prefix successes to counter changes,
failed tests to rounds and deletions to entries. Balanced trees allow
a logarithmic factor. Include the final sparse product.

## Proof

Let P=sum p, Q=sum q and D be the total pair mass. The factor d
cancels Aᵢ+Bⱼ. Conditional expected increments of uⱼ and vᵢ are
P qⱼ/D and Q pᵢ/D. The shared threshold is unbiased for each
counter individually. Thus the two first-order terms in the change
of PQ cancel by exchanging the sums. The quadratic term is nonpositive
and retirement only decreases Q. Freeze the process once it stops.
Markov bounds PQ by (2rc)² except with probability 1/(4rc).

At termination all yᵢ ≤ T. If there is an active column then max y = T.
Lower bound PQ by (1+δ)^T (1−δ)^min z. Taking logs gives min z ≥
(1−2δ)T since log(1+δ)/[−log(1−δ)] ≥ 1−δ and 2 log(2rc) ≤ δ²T.
The same conclusion holds if no columns are active.

Apply the paper's stopped tail inequality per row to the bounded
actual and estimated increments of equal conditional mean, and in
reverse order per column until retirement. Except with probability
at most (r+c) exp(−δ²T/2) simultaneously

    (1−δ)(Mu)ᵢ ≤ yᵢ + δT,
    (1−δ)zⱼ ≤ (Mᵀv)ⱼ + δT.

Later covering increments are nonnegative. For the cap, conditionally
each live round increments some counter with probability at least 1/2
since max(Aᵢ,Bⱼ)d ≥ 1/2. Pad stopped runs by successes. A lower tail
bound for L trials makes the chance of exhausting L with at most
(r+c)T successes at most exp(−L/16). Sum the error bounds.

Now (1−2δ) max Mu ≤ T and min Mᵀv ≥ (1−4δ)T. The two vectors
have equal total mass. Normalizing v by its minimum load gives a
dual feasible vector. Weak duality and (1−6δ)(1+ε) ≥ 1 give the
requested inequality against every feasible competitor.

## Finite implementation

Account for any discrepancy from the ideal process. One option is
to couple at most L rounds until the first disagreement. For each
conditional binary choice compare a dyadic uniform number with the
computed probability. A threshold error ρ costs at most ρ plus one
grid interval. For a shared threshold take a union bound over all
possible tested entries. Reserve at most 1/(8rc) for all sampling
errors. A grid with polynomially many points in r,c,k,L suffices.
Use relative precision for positive weights, rounding sums of
nonnegative terms and products with a proved error budget. Store
exponents separately. Keep the analytical vector updates exact or
prove the rounding error, using the slack in δ. For example, accumulate
positive increments with relative error at most δ in each coordinate
over the whole run and normalize by an upper bound within another
factor 1+δ. Include all resulting losses in the stated accuracy.
