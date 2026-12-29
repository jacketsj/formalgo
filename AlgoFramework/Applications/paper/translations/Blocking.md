# Dinic's algorithm

Read [MIT 6.854, Blocking Flows](https://courses.csail.mit.edu/6.854/21/Notes/n09-blocking_flows.html),
from the description of Dinic's phases through the analysis for arbitrary
capacities, and the [network convention and search proof](Network.md).
Compute the common certificate in O(n²(m+1)) time on all three targets.

## Phases

Start with zero flow. Compute residual distances d from s. If the sink
is unreachable, return the current flow and reachable set. Otherwise
freeze these labels for this phase. An arc is admissible when both
ends are reachable, its residual capacity is positive and it goes from
level i to i+1. Compute a blocking flow by the procedure below and repeat.

On any residual arc u→v before the phase, d(v) ≤ d(u)+1. A newly
positive arc is the reverse of an admissible arc and decreases the
label. Thus the inequality persists. Any new s-to-t path has length
at least d(t) by summation. Equality would mean every arc increases
the frozen label by exactly one, so it is an admissible path, contrary
to blocking. Thus the distance to t increases strictly after each
successful phase, even if it becomes infinite. There are fewer than n
successful phases, since any finite shortest path is simple.

## Blocking a level graph

Keep a cursor into each incidence list. A stack stores the current
path from s. Levels strictly increase on the stack, so it is simple.
Initially put just s on the stack. Skip inadmissible arcs at its top.
If an admissible arc remains, push it and extend the path, keeping the
cursor on this arc. A vertex with no remaining arc is dead. Pop a dead
vertex, skipping the arc that led to it at its parent. When s is dead
the phase is over. When the top is t, compute the path bottleneck,
augment along the stack, advance all cursors on newly saturated arcs
of this path, and start again from s with the other cursors retained.

No discarded arc can begin a remaining admissible path to t. The label
test stays fixed. On a level-increasing arc, residual capacity cannot
increase since its reverse cannot be used in this phase. A vertex
declared dead has had every possibility excluded, so an arc leading
to it can safely be skipped forever. This induction proves the claim
for every discarded arc, hence blocking when s is dead. Augmentation
preserves flow feasibility by the common proof.

There are at most 2m cursor advances. An extension is charged to its
eventual backtrack or to the successful path containing it. A successful
path costs O(n) for traversal, augmentation and restarting, and
saturates at least one permanently discarded arc. At most 2m paths
succeed. Including cursor initialization and residual search gives
O(n(m+1)) work per phase and the asserted overall bound.
