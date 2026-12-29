# What the union certificate implies

The D19 union certificate bounds sinks by 26 φ T d on **A**. The mixing
conclusion concerns d restricted to **A ∖ R**. A sink can be removed later.

## Counterexample to the proposed implication

Take the path u—w—x—v with capacities 1, 1000, 100000. Give {u,w,v} one top
label and x another. Take A = {u,w,v}, R = {w}, φ = 1/1000, T = 10.
The weights d on (u,w,v) are (0,1000,100000).

* The internal boundary of R has weight 1 = φ d(R). Its removed weight 1000
  is below d(A)/(6T). Diamond holds by absorbing exterior degree in place.
* Each choice of outer sources sends either zero or one unit from u to w
  with congestion at most one. The sink is within 26 φ T d(w) = 260.
* Only v has positive active weight, so mixing is trivial. Adding the new
  boundary gives u weight one. A unit demand between u and v is impossible
  in G[A] at any congestion.

This tests the summary properties alone. Whether the game actually returns
this R is a separate question.

## Repair in D22

Use the union certificate to bound sources in one final fair cut. Write s₀
for the capacity into R in G[A] restricted to A ∖ R. Use s = s₀ + εφd,
t = 12φd restricted to A ∖ R, γ = εφ/2, α = 1+ε with 0 < ε ≤ 1.
Write S for the auxiliary cut and B = S ∩ A.

1. If s₀ routes with congestion K to sinks bounded by ηd, summing divergence
   over C gives s₀(C∩A) ≤ K δ(C) + η d(C∩A). The diamond bounds on d and
   δ(C∩A) then give β′ = max 1 (K + (η + 13φ + γ)(κ+2)) for `aux_quality`.
   D19 supplies K = 2T and η = 26φT.
2. Retain original flow on edges inside A ∖ B. Each remaining vertex gets
   at least half of s and half of the incoming boundary from B. The εφd/2
   offsets any loss to x. Terminal t-edges vanish on R. Scale by two and
   prune to the boundary from A ∖ (R ∪ B) into R ∪ B. Sinks are bounded by
   24φd on surviving active vertices. Paths may traverse R ∖ B.
3. Use this flow in G[A] for mixing and boundary routing. The two size
   estimates follow by comparing S to {s}. Budget congestion five when
   adding the unit boundary flow to twice the routing. For simultaneous
   mixing, sum over disjoint parents at each depth, then over the depth
   bound. Parents of output clusters can be nested.

The stronger restriction of paths to A ∖ (R ∪ B) stays retired. See
`X5.resolved.md` for its separate counterexample.
