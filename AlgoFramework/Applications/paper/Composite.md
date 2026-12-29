# Covering demand by admissible processing schedules

We have a finite set of customers and a finite collection of available
configurations with a rational probability law. Each configuration has
a finite typed processing system. A starting type is ready at a specified
time. An operation starts no earlier than its release time, takes a
nonnegative duration, consumes an integer amount of resource and delivers
one output type. Times are natural numbers. Each customer accepts a group of
output types, with an individual deadline. The resource budget is fixed.
A derivation must include at least one certified operation.

Assume for each customer that the probability mass of configurations with
no qualifying derivation by the deadline is at most q, for 0 ≤ q < 1.
For any outstanding set S, independent choices leave some customer
unserved after n choices with probability at most |S| qⁿ. There is also a
deterministic procedure serving S in n choices if |S| qⁿ < 1.

## Proof

For each configuration compute a table of earliest qualifying finish times.
In the search, remember whether a certification has occurred and cap used
resource at one past the budget. At identical type and summary state, an
earlier finish can always replace a later one because waiting is allowed.
Minimize the resulting table over each customer's accepted outputs. Comparing
its entry with the deadline is equivalent to existence of a qualifying
derivation. An absent entry fails the test.

Precompute those Boolean answers once. A choice clears exactly the customers
whose answers are true. The repeated-trials argument now applies to the
given miss bound. In particular the greedy procedure can inspect the tables
without enumerating derivations. Its conclusion is independent of how the
optimum tables were computed.
