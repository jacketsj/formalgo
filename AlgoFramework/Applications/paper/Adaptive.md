# Adaptive elimination

A finite set of candidates is left. Each round uses a fresh draw w from
the same finite rational law. The elimination procedure may use both w
and the entire current set S. It is only required that each survivor was
already in S and that a specified event E(S,i,w) occurred for each survivor
i. For every S and i the event has mass at most q, where 0 ≤ q < 1.

With n independent draws the probability of any survivors is at most
|S| qⁿ. If the bound is strictly below one, choosing an action that minimizes
the next number of survivors guarantees extinction within n rounds.

## Proof

Each surviving candidate can be charged to its own event. Hence the expected
number of survivors is at most q times the current number. Iterate this
inequality. A nonempty set has size at least one. The minimum is at most
the expectation, so the same bound holds deterministically for greedy choices.
No independence among the individual events in one round is needed.
