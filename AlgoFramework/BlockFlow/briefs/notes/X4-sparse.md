# Sparse cut-matching implementation

The L9 model proves correctness for any admissible round policy. Its
current `ofFairOracle` chooses a projection partition and a matching
classically, and the analysis carries the full matrix. LRW Appendix A
uses only sparse matchings in the actual algorithm. The following
realization keeps the large flow witnesses in the correctness proof.

## Scalar projection replay

Represent each undirected matching by a list of oriented endpoint
records `(u,v,w)`, interpreted symmetrically. Duplicate endpoint pairs
are permitted, and loops have zero update. For a new sign vector σ,
start with unnormalized projections `z(v)=d(v)·sgn(σ(v))`. For each
previous matching, scan its records into a fresh accumulator, keeping
the old z read-only. A record adds

`w/2 · (z(v)/d(v) − z(u)/d(u))`

to the new value at u and its negative at v. Initialize the new vector
to z. This gives the projection of exactly `fmUpdate` by linearity.
Replay over the stored matching history, then divide by d. Only
positive-degree active vertices participate in the split and only
vertices with positive matching weight require an update; padded
weights are retained in the representation proof. The record scan
and vector initialization cost O(n + M) per old matching, with M its
record count. A T-round game therefore uses O(T²(n+M)) scalar work
for projection replay. A finite list is used as a mathematical
stream; execution costs are assigned to indexed reads and writes.

The proof of `rst_partition` already gives a constant number of
weighted scans. Center the projections, choose the sign having at
least half the squared energy on its negative side, and put
`t² = Q/(9 d(Ap))`. The right test p≥−t can be computed as
`p≥0 or p²≤t²`; the left test p≤−3t/2 as `p≤0 and p²≥9t²/4`
when t>0. If the right-side mass is less than half, use left p>0
and right p≤0. Zero energy gives the empty left and entire right set.
The separator itself can use sqrt in the correctness proof. No
square-root computation is needed for the two sets or the fair call.

## Sparse decomposition by vertex elimination

LRW proposes dynamic trees to generate O(m) implicit paths. For this
application it suffices to produce their weighted endpoint pairs,
with a ghost multicommodity routing guarantee. The following
alternative has near-linear elementary operations and uses ordinary
adjacency lists and minimum-priority queues.

For a signed flow f with inflow t₀−s₀, retain one directed positive
arc per nonzero original nonloop edge, oriented with f and weighted
by |f|. Add a distinct source copy and sink copy of each vertex, with
zero-distance arcs of weights s₀ and t₀ respectively. An arc from a
source copy enters its original vertex and a sink arc leaves its
original vertex. Zero weights and self-loops are discarded. The
original vertices have zero net imbalance; the copies have exactly
the specified source or sink imbalance. There are at most
M=m+2n live arcs. Each arc has, for the proof, an original-graph
flow routing its own weight between the original positions of its
endpoints; the sum of their absolute edge loads is bounded by |f|.
The implementation stores only the endpoints, amounts, and handles.

Eliminate an original vertex v by repeatedly pairing an incoming arc
(a,v) of weight x and outgoing arc (v,b) of weight y. Remove
δ=min(x,y) from both and add a shortcut (a,b) of weight δ if a≠b.
Discard the exhausted arcs. If a=b, their δ flow forms a cycle and is
discarded. The remaining portions and shortcut inherit valid route
witnesses by scaling and summing the two consumed portions. Pointwise
absolute loads do not increase, since each old portion is used at
most once and the triangle inequality applies to concatenation.
Net imbalance at every endpoint is preserved. Conservation and
positive weights at v imply either both an incoming and an outgoing
arc exist, or neither exists. No shortcut touches v, so each pairing
reduces its live incident count by at least one. The total live arc
count never increases, because at least one old record is exhausted
for each new record. After at most the original incident count of
pairings v is isolated and can be removed. Source copies remain
outgoing-only and sink copies incoming-only throughout. After all
original vertices are eliminated, every arc goes from a source copy
to a sink copy. Reading their endpoint records gives a sparse pair
matrix with the desired row and column totals and the ghost routing
witness. Parallel endpoint records require no aggregation for the
projection scan.

For the cut-matching round, use the restricted fair flow on A\S,
scaled by 1/(12φ). Its net deficit and surplus give s₀ and t₀. The
existing `round_flow` proof shows s₀≥d/24 at surviving left sources,
and t₀≤d at surviving right sinks and zero elsewhere. Retain a
fraction desired(v)/s₀(v) of every output record starting at v
(define the fraction as zero when s₀=0). This gives exactly the
desired source mass and reduces all sink masses and edge loads.
Symmetrize the endpoint masses with one undirected record per
retained source-sink pair. This avoids reconstructing a path-pruned
edge vector before decomposing it again for the matching.

## Operation counts

Choose an original vertex of minimum live incident count among the
remaining original vertices. With k remaining vertices the total
of their incident counts is at most 2M, so the chosen count is at
most floor(2M/k). The sum over all k is bounded by
2M(1+clog₂ n), grouping the count interval into dyadic batches.
Each local pairing performs a constant number of scalar and arc
operations. A global Dynamics model records each local pairing path
and its actual count, and each vertex removal decreases the number
of remaining originals. This proves termination and the aggregate
number of arc surgeries, including exhausted/zero arcs.

A sparse provider uses stacks of incoming and outgoing live arc
handles, with lazy deletion. A dead handle is skipped at most once
per endpoint list; each shortcut creates at most two list entries.
A surviving handle may be read again at later pairings, which are
already charged. A degree table is changed only at affected endpoints.
Maintain a priority queue of immutable degree snapshots `(degree,v)`;
whenever a live degree changes, push its new snapshot. Pop and
discard inactive or stale snapshots until the first live snapshot
matching the current degree. The invariant that each remaining
vertex has a current snapshot and the priority queue contract show
that this vertex is of minimum incident count. The total number of
pushes and pops is bounded by n plus a constant times the pair count.
`Engine.Priority.Queue` and `Engine.Priority.Leftist` supply the
functional and heap comparison contracts. Lazy adjacency storage
requires a separate provider proof; a reference implementation that
searches mathematical lists must not charge those searches as unit
work. The intended resulting bound is O((m+n)log²(m+n)) elementary
work and O((m+n)log(m+n)) handles, within the LRW polylog goal.

## Interfaces and remaining implementation obligations

1. Generic weighted arcs, elementary splice operation, invariant of
   positive nonloop arcs and exact net imbalances, and preservation of
   ghost load witnesses. Use indexed arc occurrences to handle equal
   parallel records.
2. Local and global elimination Dynamics, existence of transitions
   for all valid states, exact terminal masses, and harmonic priced
   bounds on the number of arc surgeries. Separately implement the
   stale-list and priority-queue service with the counted operations.
3. Embed a signed routing into the balanced-interior instance, project
   its terminal records to sparse matching data, and prune by source
   scaling. Connect the result to the existing `CMGMatching` contract.
4. Sparse projection replay on record histories and the explicit
   linear-scan partition. Replace the L9 policy's choices by these
   providers and relate replay state to the analysis matrix.
5. Compactly reindex an auxiliary graph to its parent cell, or traverse
   only the parent's incident edges and cut incidences. The current
   full indexing includes zero-capacity vertices and edges outside the
   parent. Work charged independently to every recursive parent must
   use the restricted representation. The D19 and D22 routing
   witnesses are proof certificates rather than data the fair-call
   service must materialize, so their potentially dense composition
   does not enter the algorithmic representation.
