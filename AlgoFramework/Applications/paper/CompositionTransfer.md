# Composition transfer trials

Frozen library revision `2702510`. Each task goes to a separate GPT-6.2 Sol
agent at medium reasoning effort with a fresh context. Read-only inspection
of the library, examples, and Mathlib sources is allowed. No Lean invocations,
interactive feedback, or outside help before `Applications/submit NAME`.
Only the first submitted file counts. Record subsequent repairs separately.
Timing starts when the agent opens the task. There is no time limit.

Success requires all requested results, no placeholders, axioms or changes to
the library, and a zero exit status on the first submission. Helpers local to
the proof are allowed. Use the existing framework where it helps. No machine
theorem is requested.

## Bottleneck

Given any finite directed adjacency lists with natural edge weights and a
source, find a path minimizing its largest edge weight to every vertex.
Define path semantics independently, including the empty path of cost zero.
Prove optimality and correct treatment of unreachable vertices, and prove
for every threshold that the output at a vertex is present and at most the
threshold iff there is a walk to it using only edges at most the threshold.
Use an actual heap-based solution with an arbitrary store. Derive the bounds
on pushes, successful pops and comparisons in terms of the input volume.

## NoisySearch

Find an unknown natural in a half-open interval of length `2^n` by recursive
binary search. A query at a pivot returns a PMF on booleans for the predicate
that the unknown is below the pivot, with error at most `δ` for every pivot.
The next query must depend on the earlier answer. Define the distribution
of the output. Prove for all valid inputs that the output is exactly the
unknown except with probability at most `n * δ`. Include the zero-round
case. Prove the number of queries is n on every reply path, including
erroneous ones, using the same search algorithm.

## BufferedMap

Implement an initially empty mutable map with arbitrary keys with decidable
equality and arbitrary values. Support reads and overwriting puts. Buffer
writes in a newest-first list and flush the whole list to a base map when
a positive capacity is reached. Prove refinement of the ordinary functional
map for every adaptive client, including repeated keys. Prove the buffer
always stays below capacity from the initial state, and over any finite
request sequence the total number of entries flushed is at most the number
of puts. Count actual entries flushed. No cost model for reads is required.
