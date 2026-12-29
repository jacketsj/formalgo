# Fresh Sol authoring on the retained problems

Use the theory at `2702510` with fresh GPT-6.2 Sol agents, high reasoning
effort for the first three tasks (BFS, DFS and treap), and medium effort for
the remaining tasks. A separate context receives a mathematical target. Only generic
library source (Engine, AlgoFramework, CompilerLab, Staging, MachineKit as
needed) and Lean and Mathlib sources may be consulted. Earlier problem
solutions, archived drafts and task-specific imports are off limits. Each
agent starts its own UTC clock in `Applications/logs/NAME-start`. The first
Lean invocation on the draft is `bash Applications/submit NAME`, optionally with `--stdin` for a draft-only run. No interactive
feedback or pilot runs. Subsequent repairs never change the score.

The rows follow [Results by problem](../../RESULTS.md#results-by-problem).
A row may have several distinct obligations. Score each actual target
separately. In particular, a geometric sublemma does not count as an LP
solver. The following scopes identify the mathematics to check.

| ID | Target |
|---|---|
| FreshBFS | Directed adjacency lists, shortest hop counts with unreachable vertices, linear queue work for FIFO. |
| FreshDFS | DFS on a symmetric finite graph, termination, parent paths, closure and the Trémaux no-cross-edge conclusion. |
| FreshDijkstra | Directed nonnegative natural edge weights, all shortest distances or absence, actual heap queue and comparison bounds. |
| FreshTreap | Supplied priorities, valid split, ordered merge, fresh insert and delete, membership and height-based split and merge costs. |
| FreshLabels | Fractional consistency to threshold labels with coverage, locality, and bounded load. |
| FreshCover | Sparse metric cover from fractional labels, proving radius, ball coverage and simultaneous overlap bound. |
| FreshPadding | A distribution of partitions from fractional data, with bounded radius and a per-point padding probability. |
| FreshPacking | Normalized nonnegative packing LP. Define a solver, prove feasibility and a quantitative objective guarantee. |
| FreshEllipsoid | Multidimensional ellipsoid method for finite inequalities with inner and outer ball promises. Show feasibility with an explicit iteration budget. |
| FreshQueue | Two-list FIFO from empty, all command sequences, list semantics and amortized transfer bound. |
| FreshStack | Bounded LIFO with overflow and underflow. Show refinement for all clients. |
| FreshStore | Versioned key-value store with LIFO snapshot and rollback, command-stream equivalence and read comparison bound. |
| FreshIndex | Three-way random index from independent fair bits. Show uniform output mass, exact bounded-retry failure and bit bound. |
| FreshCounter | Binary increment including carry, arithmetic correctness and amortized flips. |
| FreshCodec | Run-length encode/decode, lossless round trip and linear work. |
| FreshReverse | In-place linked-list reversal with a disjoint frame and a linear traversal bound. |
| FreshGCD | Euclid by remainder. Prove the gcd result and a logarithmic bound in the second input. |
| FreshRefresh | Sparse refresh component of the flow scoping work. Bound total threshold refreshes by cumulative movement. |
| FreshSubstitution | State representation change for a history-dependent operation. Transfer a bound and the observable contract to adaptive clients. |

The run stopped after BFS, DFS, Dijkstra and treap. Cover, Packing and
Ellipsoid were interrupted before submission. Their original start times are
in [interrupted](../logs/interrupted/). No other rows were attempted.

The procedure measures authoring once per task. Run-to-run variance and
changes in the scope of historical tasks prevent a causal conclusion about
usability from comparing aggregate rates. For a claim of improvement,
repeat the same problem and obligations under controlled conditions.
