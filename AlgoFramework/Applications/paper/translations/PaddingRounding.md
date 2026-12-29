# A random padded partition

Read Krauthgamer and Roughgarden, [Metric Clustering via Consistent
Labeling, Figure 2 and Lemmas 3.7–3.8](https://theory.stanford.edu/~tim/papers/decompose.pdf#page=14).
Use their fractional scores as input. Translate the following
first-matching rule with a shared tape and integral thresholds.

## Claim and algorithm

There are n>0 points with a natural distance d which is symmetric, has
zero diagonal and satisfies the triangle inequality. Inputs include
radii r,R, a positive denominator D and natural tables x(c,v), y(c,v)
in [0,D]. A positive x(c,v) implies d(c,v) ≤ R. The x scores at each v
sum to at most D and the sum of y(c,v) divided by D is at least a
rational q. For all c,u,v, if d(u,v) ≤ 2r then y(c,u) ≤ x(c,v).

Draw n independent uniform pairs (c,t) of a point and a natural below D.
For every vertex w process the same list in order, assigning the center
of the first pair having some u with d(u,w) ≤ r and t < y(c,u). If
there is no such pair assign w itself. Compute the full label list.
Prove on every draw list the label of each vertex is a point within R.
Equal labels thus define a partition. For each v separately prove that
its whole r-ball receives its label with probability at least q/4.
Give all three time theorems for the supplied tape and data with an
explicit polynomial bound in n and tape length. The pointwise theorem
must specify length and every label for arbitrary natural data. Prove the
probabilistic statements for that same output on encoded draws.

## Proof

A matching witness u satisfies t < y(c,u) ≤ x(c,w) since r ≤ 2r.
Thus c is within R. Fallback uses distance zero.

Fix v. Call a draw favorable if t < y(c,v) and decisive if t < x(c,v).
Every favorable draw is decisive by the zero diagonal and it matches
every w in the ball by taking u=v. Conversely a match at such a w uses
a witness u with d(u,v) ≤ d(u,w)+d(w,v) ≤ 2r, and hence is decisive.
So if the first decisive draw is favorable it supplies the first match
at every w, including v.

The rates of the two events are the column sums divided by nD. In n
draws the expected number of favorable draws is at least q and the
expected number of decisive draws is at most one. The probability that
the first decisive draw is favorable is therefore at least q/2. Indeed
at position j starting at zero the probability of no earlier decisive
draw is at least 1−j/n, which sums to at least n/2. This stronger
estimate is welcome. The full list can be computed in
O(n(tape.length (n+1)+1)) work plus input overhead.
