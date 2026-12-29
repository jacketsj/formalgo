# A sparse cover from fractional scores

Read Krauthgamer and Roughgarden, [Metric Clustering via Consistent
Labeling, Figure 3 and Theorem 4.1](https://theory.stanford.edu/~tim/papers/decompose.pdf#page=16).
Here the fractional scores are supplied. Use a fixed number of integral
thresholds and count duplicate rows in the overlap bound.

## Claim and algorithm

There are n>0 vertices, a positive denominator D, nonnegative natural
distance d and radii r and R. The natural scores x(c,v), y(c,v) are at
most D. Positive x requires d(c,v) ≤ R. At every v the sum of x(c,v)
over c is at most K D and the sum of y(c,v) is at least D. Suppose
y(c,v) ≤ x(c,w) for every w in the closed r-ball about v.

Use nℓ independent uniform pairs (c,t) of a vertex and a natural below D.
For each pair output a complete row with a one at w if t < x(c,w)
and zero otherwise. With probability at least 1−n(2⁻ˡ+2⁻ˡ), prove
simultaneously that selected vertices are within R of the corresponding
row center, every r-ball is fully contained in some row and each vertex
belongs to strictly fewer than 2Kℓ+ℓ rows. Prove the size and every
entry of the entire table on arbitrary natural inputs. For this same
result on the supplied tape, give time O(tape.length (n+1)+1) plus
input cost on all three targets.

## Proof

For fixed v, a draw below y(c,v) includes the entire ball in its row by
domination. The probability of such a draw is at least 1/n by summing
interval lengths. The probability of missing the ball in nℓ trials is
at most 2⁻ˡ by blocking into groups of n. Membership of v in a row has
probability at most K/n, so the number H of hits has expectation at
most Kℓ. Independence gives E[2ᴴ] ≤ exp(Kℓ) ≤ 2^(2Kℓ). Markov's
inequality bounds the probability of 2Kℓ+ℓ hits or more by 2⁻ˡ. A
union bound over the two errors and all vertices proves the assertion.
Every positive entry has positive x and therefore the radius bound.
Each output entry requires one threshold comparison.
