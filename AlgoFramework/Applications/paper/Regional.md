# Covering regions by constrained walks

Stations and destination vertices lie in the same directed graph with
nonnegative integer lengths. A region names a list of acceptable vertices
and a deadline. A station serves a region if some walk from the station
finishes at any of these vertices by the deadline, includes a marked edge,
uses at most H edges and pays total toll at most T. Edge marking and
nonnegative tolls are given functions of the edge label.

For each station, optimize with the three history predicates together.
Taking the minimum over a region suffices because any faster walk also meets
the deadline. Cache this table once. Suppose a random station fails to serve
any given region with probability at most q, where 0 ≤ q < 1. Starting with
any set of regions, the expected number remaining after n independent draws
is at most the initial count times q to the n. Failure has probability at
most that bound. Greedily minimize the count remaining instead and the same
bound below one guarantees that every region is served.

Give the probability and greedy guarantees for the executable results.
Expose the total operation bounds including table construction. Keep these
independent of the correctness proof. Allow overlapping or empty regions.
