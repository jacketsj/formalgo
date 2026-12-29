# Sparse cover from metric data

Read Krauthgamer and Roughgarden, [Metric Clustering via Consistent
Labeling, Figure 3, Theorem 4.1 and Corollary 4.2](https://theory.stanford.edu/~tim/papers/decompose.pdf#page=16).
Use the following approximate LP variant. Import only Engine.WithAveraging.

Given a natural metric on n>0 points, r≤R and positive ℓ, compute a
cover by clusters of radius at most R about their reported centers.
Every closed r-ball must be contained in one cluster. For every
competing cover of overlap K in [1,n], achieve overlap strictly below
4(K+1)ℓ+ℓ, counting duplicates. Both conditions must hold simultaneously
with probability ≥1−2n·2⁻ˡ. Compare to families of one subset per center.
Taking unions at identical centers never increases overlap.

Return all centers and the full membership table on arbitrary supplied
tapes. Prove an explicit polynomial bound in n, ℓ and tape length on
all three targets. No guessed K, score tables or certificates are inputs.

## Algorithm and proof

Consider guesses k=1,…,n with score n−k and unit cube variables x(c,v)
and y(c,v). Set X(c,v)=x(c,v) when d(c,v)≤R and zero otherwise.
With L=4(n+1) use the comparisons

    L sum_c X(c,v) ≤ L k              for all v
    L ≤ L sum_c y(c,v)                for all v
    L y(c,v) ≤ L X(c,w)               if d(v,w)≤r

Use zero on both sides of inactive rows. There are s=2n+n³ rows with
all-ones bound B=L(n+1). Use T=s B²+1 and select the best passing guess
as in the affine guide. For a competitor use membership for x and
full ball inclusion for y, establishing feasibility at K. Thus k≤K.
All R-balls give a competitor at n.

For the returned integer counts write D=L T, F=L X, G=max(0,L y−T).
The residuals give G(c,v)≤F(c,w) if d(v,w)≤r, ∑G≥D−(n+1)T≥D/2
and ∑F≤kD+T≤(K+1)D at every v. Take 2nℓ independent pairs (c,t)
uniform on Fin n × Fin D. Each yields one cluster of all w with
t<F(c,w), necessarily within R. A draw below G(c,v) contains the
whole ball and has probability at least 1/(2n). The miss probability
is at most 2⁻ˡ. Expected membership is at most 2(K+1)ℓ. The exponential
moment bound gives probability at most 2⁻ˡ of 4(K+1)ℓ+ℓ or more hits.
Union bound over both failures and all vertices. Choosing logarithmic ℓ
gives logarithmic approximation with high probability. Include n solves
on s by 2n² tables, row checks, construction and final scans.
