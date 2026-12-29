# Nonnegative shortest paths with a minimum queue

Read Jeff Erickson, [Shortest Paths, section 8.6, Lemma
8.3](https://jeffe.cs.illinois.edu/teaching/algorithms/book/08-sssp.pdf#page=14).
Use Dijkstra's algorithm with duplicate candidates instead of decreasing keys.

## Claim and procedure

Input is n directed adjacency lists with m pairs of destination and
nonnegative natural weight, and a source. Assume the source and every
destination are below n. Return n distances in vertex order. Each answer
is absent exactly when unreachable and otherwise is the least total
weight of a walk. Define the walk relation independently by the zero
walk and extension by an edge. Prove total time O(n+(m+1)(log₂(m+1)+1))
on all three targets and the corresponding queue key comparison bound.
Both bounds include the actual minimum queue, with arbitrary ties.

Start with n blank labels and put the source with cost zero into a
minimum queue ordered by the second component. Extract (u,d) with a
least label. If u is recorded do nothing, otherwise assign it d and
issue (v,d+w) for every edge (v,w) from u. Return the table at exhaustion.

## Proof

Every candidate has a walk by induction on creation. A recorded value
also has one. All keys are valid by the input promise. On any walk to
an unrecorded vertex consider the first unrecorded vertex. Its prefix
has a pending candidate of no greater cost. For the source this follows
from initialization. Otherwise the preceding vertex was recorded at a
minimum by the induction hypothesis and issued a candidate along this
edge. A candidate for a blank entry cannot have been discarded.

Nonnegativity makes that prefix no more expensive than the whole walk.
Thus at each first assignment the minimum candidate is optimal, and at
exhaustion all reachable vertices are present. This argument depends
only on membership and minimum selection, so any permutation preserves it.

The table costs n. The sum of row lengths over blank entries pays for
each scan and batch of insertions once. A stale candidate is free of
new work. With at most m+1 insertions and as many removals, the queue
uses O((m+1)(log₂(m+1)+1)) work and comparisons. Apply the supplied
minimum-queue contract and request its separate key comparison count.
