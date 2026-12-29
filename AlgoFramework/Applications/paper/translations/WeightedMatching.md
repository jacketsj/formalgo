# Single-pass approximate maximum-weight matching

Read Ghaffari and Wajc, [Simplified and Space-Optimal Semi-Streaming
for (2+ε)-Approximate Matching](https://arxiv.org/pdf/1701.03730#page=3),
Algorithm 1, Observation 2.1 and Lemma 3.1 in sections 2–3.1.
Translate **all of Algorithm 1** and its guarantees. The separate
space improvement of Algorithm 2 is outside this theorem.

## Claim

The input consists of n, positive integers a and b, and a list of m
triples (u,v,w) with u,v distinct and below n and w a positive integer.
Use ε=a/b. A matching is a list of input triples whose concatenated
endpoint list has no duplicates. Return a matching M such that for
**every** matching N,

    b weight(N) ≤ 2 (a+b) weight(M).

Prove O(n+m+1) total time including the output. Also prove the retained
stack bound for every input prefix. For any natural k such that
(b+a)^k > W b^k, with W an upper bound for every w, at most n k
edges are stored. Count live edges in the algorithm, not memory of a
particular machine. No optimal matching, certificate, order beyond
the input order or free oracle is supplied.

## Algorithm

Keep n prices, initially zero, and an empty stack. For each edge let
s be the sum of its two prices. Skip it if b w < (b+a) s. Otherwise
raise both prices by d = w − s and push the edge onto the stack.
After all m edges, start with n free vertices and empty M. Pop the
stack in reverse arrival order. If both endpoints are free, mark both
and put this edge in M. Return M. Each input item and each retained
item takes constant work, plus two initializations of length n.

## Proof

Prices never decrease. As soon as an edge arrives its two prices
cover b w after scaling by b+a, since on acceptance the new sum is
s+2d. Sum this over any matching using disjointness. The sum of all
final prices is twice the sum D of accepted increments.

Use backwards induction for the second pass. Start with any matching
on later edges and let U be its occupied vertices. At each pop, compare
the expression

    weight(M) − sum of prices on U.

Evaluate prices just after the push before popping, and just before
the push after popping. If the edge is blocked, the sum on U falls by
at least d. If taken, the two new marks cost s at the earlier prices
and weight increases by w. In either case the expression grows by
at least d. With natural numbers move the subtractions to the other
side. Equivalently, run on the suffix recursively, then take or skip
the current edge on return. This proves weight(M) ≥ D. Disjointness,
correct marking and origins follow directly by induction.

For the live stack, a price after its first rise is at least 1, stays
at most W, and each subsequent rise multiplies it by at least (b+a)/b.
Thus after r+1 rises it satisfies b^r price ≥ (b+a)^r. No vertex
can rise k+1 times. Count one endpoint per accepted edge to get n k.
This applies to every prefix, including the empty one.
