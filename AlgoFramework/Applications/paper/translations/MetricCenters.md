# Covering a metric space by k balls

Read [Jeff Erickson, Approximation Algorithms, lecture 31, pages
11–12](https://courses.grainger.illinois.edu/cs473/sp2016/notes/31-approx.pdf#page=11),
the farthest-first method of Gonzalez and its proof. We allow
repetitions and use a finite initial value for each distance.

## Claim

For n and k positive, read n−1, k−1 and a flat row-major table of
natural distances. Assume symmetry, the triangle inequality and zero
diagonal. Return two functions on the n points, counts c of total k
and a distance v at every point. Each v(x) must be realized by a
positive-count point and bound the distance to every such point
from below. For every competitor c' assigning its k centers to points
and every natural r such that each x has d(x,c'(j)) ≤ r for some j,
prove v(x) ≤ r+r for every x. Allow k > n. Bound the work on all
inputs by O((n+1)(n+k+1)) on all three targets.

## Procedure and proof

Start with zero counts and let v₀(x) be the maximum distance in row x.
At step t choose pₜ maximizing vₜ, increment the count of pₜ and set
vₜ₊₁(x) to the minimum of vₜ(x) and d(x,pₜ). Perform k steps.
The initial row maxima take O(n²) time and each step takes O(n).

After t steps c counts the occurrences in the first t choices by
induction. Its sum is t. After one or more steps v is the minimum
over those choices, since the initial row maximum is at least the
distance to the first choice. The minimum is attained by some choice
and a point has positive count exactly when it appears. This proves
both distance claims. The running minima decrease weakly.

Extend the mathematical sequence by a further choice pₖ without
doing an additional update. Assign each of the first k+1 choices to
one competitor center within r. Two choices i<j≤k have the same
assigned center. Their distance is at most r+r by symmetry and the
triangle inequality. This includes the case of repeated choices.
Now vₖ(x) ≤ vⱼ(x) ≤ vⱼ(pⱼ) ≤ d(pⱼ,pᵢ) ≤ r+r, by monotonicity, the
choice at step j and inclusion of the earlier choice i.
