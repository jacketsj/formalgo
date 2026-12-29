# Directed networks and certificates

All three flow trials use this convention. The input has n≥2 vertices,
distinct terminals s,t, and m directed edges with natural capacities.
Each edge has its own identifier and two distinct endpoints. Parallel
and antiparallel edges are allowed. Provide incidence lists containing
both orientations once per edge, with the direction and the edge
identifier. This is a promise on the input representation. A traversal
of all the lists examines 2m entries. Indexing by vertex or edge and
inspecting or changing one value cost constant time.

Return one natural amount f(e) per edge and the membership indicators
of a set S of vertices. Require 0 ≤ f(e) ≤ c(e), with inflow equal to
outflow at each nonterminal. The value is net outflow at s. Require
s ∈ S, t ∉ S and value equal to the sum of capacities leaving S. Prove
that no other feasible flow has larger value and no other separating
cut has smaller capacity. Prove the stated total work for each of the
three models on promised inputs, including initialization and the
construction of both outputs. Use exact capacities. No probabilistic
assumption, external search oracle or unimplemented subroutine is allowed.

## Common argument

An edge u→v contributes c(e)−f(e) residual capacity in the forward
direction and f(e) in the reverse direction. Sending δ along a residual
arc adds δ in the forward case and subtracts δ in the reverse case.
For 0 < δ ≤ residual capacity the bounds persist. The tail loses δ net
inflow and the head gains δ, independent of orientation. On a simple
s-to-t path, using the minimum residual capacity over its arcs gives
a positive integer, preserves all internal balances, increases value
by that integer, and saturates at least one used arc. Each original
edge occurs at most once on this path.

Sum net outflows over S. Internal contributions cancel pairwise, so
for a feasible flow the value is total flow leaving S less total flow
entering S. Thus cut capacity minus value is the sum of outgoing
residual capacities. This is nonnegative for every flow and cut.
If the residual graph has no s-to-t path, take all vertices reachable
from s by positive residual arcs. This set is closed under such arcs,
so the gap is zero. Equal value and capacity imply both optimality
claims by applying the inequality to each competitor.

A reachability search starts by marking s and enqueuing it. Remove
the front vertex and scan its incidence list. For each positive
residual arc to an unmarked head, record this arc as parent, mark the
head and enqueue it. Every marked vertex has a parent path from s
by induction on discovery. Each vertex enters the queue at most once.
After exhaustion every positive outgoing arc of a marked vertex has
a marked head. Thus induction on paths gives exactly the reachable set.
For distances, give s label 0 and each discovered vertex its parent's
label plus one. The queue contains a nondecreasing sequence at two
consecutive levels. Each removal respects that invariant because new
labels are one above the removed label. Every scanned positive arc
from u to v therefore has label(v) ≤ label(u)+1. Summing on any path
and using the parent paths proves shortest distances. Use n for
unreachable vertices. Parent paths have length below n. Arrays for
marks, distances and the queue suffice in O(n+m) time.
