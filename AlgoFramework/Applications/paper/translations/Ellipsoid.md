# Ellipsoid LP feasibility in arbitrary dimension

Read [Williamson, ORIE 6300, Lecture 20](https://people.orie.cornell.edu/dpw/orie6300/Lectures/lec20.pdf)
and [MIT 6.854, the central cut and shrinkage](https://courses.csail.mit.edu/6.854/21/Notes/n14-LP_algorithms.html).
Use the detailed finite precision argument here for the entire algorithm.
The shrinkage exponent is negative.

## Task

The input gives n≥2, m≥1, positive integers R,H,B and m inequalities
a·x ≤ b in n variables. The coefficients and right hand sides are
integers of absolute value at most B. Either the polyhedron is empty
or it contains a closed Euclidean ball of radius r=1/H inside the
radius-R ball about zero. Return failure exactly for the empty case.
In the other case return a feasible rational center, as integer
numerators on a known positive grid. Include the separation procedure,
every update, and time polynomial in n,m and log(2RHB), with at most
8 n(n+1)(1+⌊log₂(RH)⌋) cuts. Prove the claims for all three targets.
The input does not supply cuts, a valid trajectory or any real-number oracle.

## Procedure

Start with center z=0, positive definite shape D=R²I. Test all rows
by integer comparisons at the current center, returning it if all pass.
A violated zero row proves emptiness. For any other violated row set
u=Da, q=aᵀu. The exact reference update is

    z* = z − u / ((n+1)√q)
    D* = n²/(n²−1) [D − (2/(n+1)) uuᵀ/q].

Use η=1/(128 n²), K=4096 n⁴ H². Store z,D on the 1/K grid. Replace
√q in z* by h=⌈K√q⌉/K, then round center coordinates down to the grid.
Compute D* exactly as rational expressions, multiply by (1+η)², round
entries down to the grid and add (n/K)I. Equal entries receive identical
rounding. Use integer square comparisons by binary search for h and
integer division for grid rounding. Use a fixed horizon T equal to
the stated cut bound. Report failure after T unsuccessful tests. Also
report failure on a nonpositive q, or if a center or shape entry would
exceed P=(8 n m R H B)^200 in absolute value. The latter safeguards
bound arithmetic even on empty instances.

## Proof

Consider the promised ball if it exists. Inductively it is inside the
current ellipsoid z + D^(1/2) unitBall. A violated row retains all of
the ball on the good side of the central cut. In coordinates of that
unit ball with cut normal as the first basis vector, the new center
is shifted −1/(n+1), and the new semiaxes are n/(n+1) parallel to
the normal and n/√(n²−1) orthogonally. At first coordinate t in
[−1,0], substitute 1−t² for the maximal squared transverse radius.
The new squared ellipsoid norm is 1+2(n+1)t(t+1)/n² ≤ 1.
Thus D* is positive definite and the exact update retains the ball.
The product of the axis ratios is at most exp(−1/(2(n+1))) by
log(1+x) ≤ x applied to the parallel factor and squared transverse factor.

An ellipsoid containing a translate of an r-ball has width at least
2r in every direction. Consequently D and D* dominate r²I, so q≥r².
In the D* norm the unrounded center step has length 1/n. Substitution
of h causes displacement at most 1/(n K r) in this norm. The coordinate
rounding adds at most √n/(K r). The sum is below η. The triangle
inequality therefore justifies the enlargement by (1+η)². The spectral
norm of the symmetric entry rounding error is at most n/K by the
row sum bound. Adding (n/K)I preserves containment. Since
2n/(K r²) ≤ η, the new shape is at most (1+4η)D* in quadratic form order.
By determinant monotonicity the volume ratio is at most
exp(−1/(2(n+1)) + 2nη) ≤ exp(−1/(4(n+1))). T such reductions would
make the volume smaller than that of an r-ball, a contradiction.

For the size bound, D* ≤ n²/(n²−1) D. Each step therefore increases
the spectral norm by a factor at most exp(3/n²). Its initial value is
R² and T ≤ 12 n²(1+log₂(RH)). Each displacement has Euclidean norm at
most the square root of the preceding spectral norm plus √n/K.
These bounds are below the safeguard P throughout a feasible run.
Each formula uses a fixed number of products and divisions after the
row and column sums. The grid and safeguard keep all stored values
and intermediate integer products polynomial in n,m,R,H,B. Thus the
searches and divisions cost polynomial in the logarithms and all
matrix scans are polynomial in m,n. In the empty case a center can
never pass the explicit final row tests.

