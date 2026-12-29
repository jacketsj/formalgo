# Padded decompositions from metric data

Read Krauthgamer and Roughgarden, [Metric Clustering via Consistent
Labeling, Figure 2, Lemmas 3.7–3.8 and Theorem 3.9](https://theory.stanford.edu/~tim/papers/decompose.pdf#page=14).
Translate the following approximate LP variant. Import Engine.WithAveraging.

Given a natural metric on n>0 points, R>0 and positive a≤b with q=a/b,
return h≤2R and a random labeling of all points by centers within R.
Equal labels define the partition. For every integer t≤2R such that
some distribution over legal labelings gives each point probability ≥q
of being constant on its closed t-ball, prove h≥t. For each v the
output must be constant on its ball 2d(v,w)≤h with probability ≥q/12.
Give the full output on all tapes and polynomial time in n,b and tape
length on all three targets. No optimum, distribution or fractional
solution is given.

## Algorithm and proof

Consider 2R and min(2R,d(u,v)−1) for all n² pairs using truncated
subtraction. Score by this threshold h. Use unit cube variables x(c,w)
and y(c,u). Let X(c,w) be x(c,w) if d(c,w)≤R, zero otherwise.
With L=4(n+1)b use the comparisons

    L sum_c X(c,w) ≤ L                  for every w
    4(n+1)a ≤ L sum_c y(c,u)            for every u
    L y(c,u) ≤ L X(c,w)                 if d(u,w)≤h

Set inactive rows to zero. Use B=L(n+1), s=2n+n³, T=s B²+1 and select
the best passing candidate as in the affine guide.

For a competitor use x as the probability of label c at w and y the
probability of this label on the whole t-ball. Disjointness gives the
first two inequalities. Event inclusion proves the third. Increase t
to 2R if no larger distance exists, otherwise to min(2R, one less than
the next larger distance). The relevant pairs are unchanged. Hence
there is an exact feasible candidate of score at least t. At zero use
the identity labeling.

For the returned counts write D=L T, F=L X and G=max(0,L y−T).
The residual guarantee gives G(c,u)≤F(c,w) when d(u,w)≤h. At each v,
∑F≤D+T≤2D and ∑G≥4(n+1)aT−(n+1)T ≥3qD/4.

Draw n independent uniform pairs (c,t) in Fin n × Fin (2D). At w
take the center of the first draw having some u with 2d(u,w)≤h
and t<G(c,u). If none, take w. Any qualifying center is within R.
For fixed v a draw below F(c,v) is decisive and one below G(c,v) is
favorable. Favorable draws are decisive and qualify for the whole
ball using u=v. Any draw qualifying anywhere in the ball uses u with
d(u,v)≤h by triangle inequality, hence is decisive. A favorable first
decisive draw gives one label throughout.

Expected decisive count is ≤1 and expected favorable count ≥3q/8.
At position j the probability of no previous decisive draw is ≥1−j/n.
Sum over positions for success ≥3q/16 ≥q/12. Count n²+1 solves on
s by 2n² tables, their construction and checks, and final scans.
