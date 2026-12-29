# Minimum selection and weighted paths

Each GPT-6.2 Sol author at medium effort received the [basic checking
rules](Basic-A.md), the [minimum selection guide](../../Engine/CHOICE.md)
and the [local proof guide](../../Engine/LOCAL.md). Each had a fresh
context and a single submission without interactive feedback. The author
environment includes the semantics of a bag with minimum selection. The
heap implementation and all previous algorithms and drafts are off limits.

## Task

Prove Dijkstra's algorithm on arbitrary directed adjacency lists of
(destination, nonnegative natural weight) pairs, with valid vertices
and a valid source. Implement the traversal with a minimum-priority
collection. Return all shortest distances with absence exactly for
unreachable vertices. Prove a work bound of
`O(n + (m+1)(log₂(m+1)+1))` including the actual queue and its key
comparisons. Specify walks independently of the computation.
`Routing.Derives`, `Optimum` and `schedule.estimate Nat.log2`
with an appropriate allowance are permitted.

Request `build_all verified within work from ok` and
`build_count usage for keyComparisons from ok`. The author supplies
the program and all problem-specific arguments. The checker selects a
proved supplier, derives a separate trace theorem for that supplier,
then checks the closed word, integer and real machine theorems. The
comparison bound counts key comparisons of the supplier operations.
It does not count all comparisons executed by the machine.

| Draft | Dispatch to submission | Checking | Result |
| --- | ---: | ---: | --- |
| [BasicDijkstra01](../logs/BasicDijkstra01/first.lean.txt) | 56 s | 119 s | [Pass](../logs/BasicDijkstra01/output) |
| [BasicDijkstra02](../logs/BasicDijkstra02/first.lean.txt) | 45 s | 119 s | [Pass](../logs/BasicDijkstra02/output) |

Both proofs use the total length of rows with no assigned distance as
remaining credit. Both show that a newly assigned distance is reachable
and extend the set of pending facts along all outgoing edges. Each proof
uses nonnegativity to preserve the order of pending distances and
monotonicity of addition to compare walk extensions. The two elapsed times including verification were
175 and 164 seconds.
