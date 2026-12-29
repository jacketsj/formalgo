# Fixed-capacity cut approximators and split weights

The invocation of the integral solver in D15 would need a cut family for the
current weights of `Ipm.PriceRep.splitGraph`. A direct lift of a sparse cut
family for the original capacities does not have a uniform quality guarantee.

Consider the complete directed graph on four vertices with both orientations of
each edge, each of capacity 1. Its twelve edges have a feasible circulation
`f` as follows. Partition the four vertices into two pairs A and B. On each
edge within a pair put `f_e = 1/2`, and on each edge between the pairs put
`f_e = ε`, for `0 < ε ≤ 1/2`. Set `s_e = 1 − f_e`. All flow and slack values
are strictly positive. Symmetry between opposite orientations implies
conservation at every vertex.

The four original singleton cuts give a congestion guarantee of factor `3/2`.
For any zero-sum demand `d` passing these singleton tests, each `|d_v| ≤ 6`.
A set X of size k has boundary capacity `2k(4−k)`, while
`|d(X)| ≤ 6 min(k, 4−k)`. The ratio is at most `3/2` for 1 ≤ k ≤ 3, with
empty and full cuts automatic.

Replace every arc u→v by its split path u–e–v of arm weights `f_e` and `s_e`,
respectively. Lift each original singleton by attaching to it all split vertices
whose original head belongs to that singleton, and append singleton cuts for
all individual vertices, both original and split. Coverage and bounded overlap
hold. This is the lift that assigns each midpoint to an endpoint incident to
its heavier arm, with a consistent head choice for ties.

Take demand `d_v = 1` on A, `d_v = −1` on B and zero at every split vertex.
It is zero-sum. Each midpoint singleton passes. Each original singleton passes
since its two incident arms along the pair's internal arcs have weight `1/2`
each. Each lifted original singleton also passes since it crosses the
`f_e = 1/2` arms of both orientations of its internal arc. Thus every row has
absolute demand at most its split-graph boundary.

Let Y consist of A and all midpoints with heads in A. Exactly eight split arms
cross Y, all of weight ε. Its boundary weight is `8ε` and its demand is 2.
Consequently a congestion guarantee for the lifted family must have quality
at least `1/(4ε)`. Original capacities and vertex count stay fixed as that
lower bound grows arbitrarily. This example concerns the direct lift of a
valid fixed-capacity approximator. It leaves open other constructions of a
cut family for the changing split weights.

The auxiliary approximator of LRW Lemma 5.5 gives a routing guarantee for the
fixed auxiliary capacities, including zero-capacity edges. A residual method
using those fixed rows can therefore use their routing guarantee without a
recursive call to an oracle on the changing split weights.
