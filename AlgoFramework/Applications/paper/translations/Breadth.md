# Directed breadth-first distances

Read Jeff Erickson, [Shortest Paths, section 8.4](https://jeffe.cs.illinois.edu/teaching/algorithms/book/08-sssp.pdf#page=7), on the queue, layers and proof of shortest distances. Use the following version with delayed marking.

## Claim and procedure

Input is a list of lists of natural neighbors and a natural source.
Let n be the row count and m the total number of entries. The source
and all neighbors are below n. Loops, repetitions and disconnected
components are allowed. Return n distances in vertex order. A value is
present exactly for vertices reachable by walks from the source and is
the minimum number of steps of any such walk. Define walks independently
by the length-zero walk and extension by any listed edge. Give a total
O(n+m) time bound for all three targets, including initialization,
adjacency scans and queue operations.

Start with n blank distances and the single pair (source,0) in a FIFO.
Remove a front pair (u,d). When u has already been marked, discard
the pair. Otherwise assign d permanently, then append (v,d+1) for
every entry v in row u. At exhaustion return the distances.

## Proof

Initially the sole candidate has a walk. Every new candidate extends
a walk by one edge. All candidates remain in range by the input promise.
In queue order, the labels never decrease and all lie between the first
label and one plus that label. This holds for a singleton and for every
suffix. If the first label was d, the remaining labels are d or d+1,
so appending any number of copies of d+1 preserves both conditions.

Therefore a minimum pending label is always removed. Each recorded label
is attainable. To see minimality, on any walk consider the first vertex
not yet recorded. There is a pending candidate no larger than its prefix
length, initially from the seed or from the edge scanned at its predecessor.
Induct on the number of assignments, using minimality of the removed
label and the fact that extending by one preserves inequalities. Discarding
a duplicate leaves this argument unchanged. When no work remains every
reachable vertex is recorded.

Charge n for the table. Keep the sum of row lengths at unrecorded
vertices as credit. Each first assignment releases exactly the length
of the scan and batch just produced. Each pair is removed once and at
most m+1 pairs are issued. This proves termination and the time estimate.
