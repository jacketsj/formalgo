# Repeated trials

Let a finite collection of obligations be outstanding. A draw from a
finite rational probability law resolves some subset. Draws are independent
and identically distributed, but the resolutions within a single draw may
be arbitrarily correlated. For each obligation the mass of draws that
miss it is at most q, where 0 ≤ q < 1.

After n draws from an initial set S the probability of an unfinished
obligation is at most |S| qⁿ. A deterministic alternative succeeds by n
steps whenever this bound is strictly below one.

## Proof

Take as potential the number of outstanding obligations, written as a
sum of indicators. A surviving indicator has expected next value at most
q times its present value. This also holds for an indicator already zero.
Sum by linearity. Failure costs at least one unit of potential. Iteration
therefore gives the probability bound. Choosing a draw minimizing the
remaining potential does at least as well as its expectation in every
step, proving the deterministic claim.
