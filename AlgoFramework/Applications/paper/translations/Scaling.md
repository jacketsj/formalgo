# Maximum flow by capacity scaling

Read [MIT 6.854, Basic Flow Algorithms and Capacity Scaling, section
3](https://courses.csail.mit.edu/6.854/21/Notes/n07-flow_computation.html)
and the common [network convention and search proof](Network.md).
Translate the following claim including the common certificate.

Take capacities in b binary columns from most to least significant,
allowing leading zeroes and b=0. Each column consists of one bit per
edge. Starting from zero, a column replaces c by 2c+bit entrywise.
The resulting capacities specify the output problem. The goal is
O((b+1)(m+1)(m+n)) total work. In particular with the shortest
encoding b is at most 1+⌊log₂(max(1,max c))⌋.

## Algorithm and proof

Initially take zero flow and the cut containing just s. These match
at zero for the empty prefix. For each new bit column first double
the old flow. This preserves balance and feasibility for the new
capacities, since each new capacity is at least twice its old value.
For the old separating cut S the new gap is just the number of
one bits on edges leaving S. This is at most m.

Repeatedly search the positive residual graph from s. If t is
reachable use the parent path and its bottleneck to augment. Otherwise
finish this column with the cut of reached vertices. The common proof
shows each success preserves feasibility and decreases the gap to the
old cut by a positive integer. That gap cannot be negative, so at most
m successes occur, and at most m+1 searches suffice including the last
failure. The final cut matches the flow by closure. This restores the
inductive assertion at the longer prefix. It also covers a scale with
no augmentations and the algorithm on an empty edge set.

Each column costs O(m) to prepare. Each search, its optional two
parent-path passes and a final copy of the cut cost O(n+m). Together
with initialization and output this proves the claimed bound.

## Representing the input and the iterations

The natural capacities from Network.md and their bit columns may both
be stored. If both are used, require that folding the columns gives
precisely the stated capacities. Every bit string has this representation.
Neither the intermediate prefixes nor any flow or cut is part of the
input. Each prefix is bounded by the final capacity coordinatewise.
Consequently one can take the minimum with the original capacity after
each doubling without affecting any valid step. Account for reading
both representations. The input can have zero columns or zero edges.

The composition guide gives two useful proof rules.
`History.fold_relate_bounded` compares a fold of abstract prefixes
with states of another type and gives the next prefix bound in every
step. `History.repeatUntil` lets each inner search return a decision
and an updated state together. The old cut and the value used to bound
progress can stay in the proof. The loop need only store the changing
vectors. For the minimum of positive values, `Extremum.minimumD xs
(fun _ => True) score 1` has a positive fallback and the lemmas
`minimumD_le`, `minimumD_attained` and `minimumD_empty`.
Use `navigate` and `route` for labels with a possibly empty type.
