# A depth-first tree with no cross edges

Read Jeff Erickson, [Depth-First Search, edge classification and Lemma
6.1](https://jeffe.cs.illinois.edu/teaching/algorithms/book/06-dfs.pdf#page=5).
Use the following explicit stack argument for symmetric adjacency lists.

## Claim

Input is a list of n rows containing m natural neighbors in total, and
a natural source r. Assume every index including r is below n and that
adjacency is symmetric. Permit duplicates, disconnected graphs and loops.
Return n optional parents in vertex order. The root is its own parent.
Precisely the vertices reachable from r have parents. Prove this from
an independent inductive specification of reachability. For each present
vertex exhibit a path to r following the actual stored links along graph
edges until the root. For every adjacent pair of present vertices, one
must be an ancestor of the other, including equality. Prove total time
O(n+m) on all three targets including initialization.

## Algorithm and proof

Initialize the parent array blank and put the proposal (r,r) on a
stack. Pop (v,p). When v is already present, ignore this proposal.
Otherwise assign p to v permanently, and push (w,v) for each neighbor w
of v. The order within a batch is immaterial.

A first proposal either starts at r or comes from a present parent
with the indicated edge and an existing chain to r. This proves the
path assertion inductively. Each unmarked neighbor of a marked vertex
has an outstanding proposal from that vertex, since only a first visit
to the neighbor can consume it. The root also remains pending until
marked. Hence at exhaustion every reachable vertex is marked.

In the stack from top to bottom each later parent is an ancestor of
each earlier one. A pop preserves this, and a push prepends copies
of v, now a child of the old first parent. Previously stored links
never change. When v is first marked, every already marked neighbor
u has a proposal (v,u) on this stack by symmetry. Therefore u was an
ancestor of p, and is now an ancestor of v. This proves comparability
of every new adjacent pair. A self-loop uses reflexivity.

Use the total length of the rows at blank positions as credit. It is
m initially. A new entry pays for its entire row and the batch it
issues, and duplicates issue nothing. There are at most m+1 removals.
This gives termination and the stated bound.
