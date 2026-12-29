# L3a issue: `buildDataM_within` is false as stated

## Declaration

`AlgoFramework/BlockFlow/Impl/BuildData.lean`:

```lean
theorem buildDataM_within {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (deg : ℕ) (hdeg : ∀ v, (x.inc v).length ≤ deg) (hCost : ℕ) :
    (buildDataM x).Within (opFee hCost)
      (100 * (n + m + J + K + 1) + 20 * (deg + 2) * ∑ k, (x.cuts k).length)
```

## Counterexample / reason

The bound has no term accounting for the per-vertex residual scan over `x.inc v`
(`l3a_resBalVertex` computes `l3a_sumInflowList x v z0 (x.inc v)` and costs one
`l3a_sub` per incident-list element that is an entering/leaving edge).  The only place
`deg` appears on the right-hand side is multiplied by the total cut size
`∑ k, (x.cuts k).length`, which may be zero while `x.inc` is arbitrarily long.

Take `V = ℝ`, `n = 2`, `m = 1`, `J = 1`, `L = 0`, `K = 1`, and define `x : IpmIn ℝ 2 1 1 0 1`
by

* `x.tail _ = 0`, `x.head _ = 1`, `x.group _ = 0`, `x.groupSize _ = 0` (or `1`),
  `x.blockOf _ = 0`, `x.blockInv _ = 0`;
* `x.inc 0 = List.replicate D ⟨0, by omega⟩`, `x.inc 1 = []` for any `D : ℕ`;
* `x.cuts` is the unique function `Fin 0 → _` (so `∑ k, (x.cuts k).length = 0`);
* all scalar fields are arbitrary.

Let `deg = D`.  Then `hdeg : ∀ v, (x.inc v).length ≤ D` holds.  However, for the
vertex `v = 0`, every element of `x.inc 0` has `x.head e ≠ 0` and `x.tail e = 0`, so
each iteration calls `l3a_sub` (cost 1).  Thus `l3a_resBalVertex x zero 0` has cost
`D + 1`, and `l3a_resBalVertex x zero 1` has cost `1`.  Consequently the
`l3a_buildFinArray` computing `resBal` alone has cost `D + 2`, and `buildDataM x`
has total cost at least `D + 2`.

On the other hand the claimed bound is

```
100 * (2 + 1 + 1 + 0 + 1) + 20 * (D + 2) * 0 = 500.
```

For `D = 1000`, the actual cost is at least `1002 > 500`, contradicting
`buildDataM_within`.

## Smallest fix

Add the cost of the vertex residual scan to the bound, for example:

```lean
    (buildDataM x).Within (opFee hCost)
      (100 * (n + m + J + K + 1) + 20 * (deg + 2) * ∑ k, (x.cuts k).length
        + n * (deg + 1))
```

(Equivalently, add `∑ v, (x.inc v).length`.)  Alternatively, add a hypothesis that
each `x.inc v` is nodup and consists exactly of the incident edges (as in
`IpmIn.Rep`), so that the total incidence-list length is bounded by `2 * m`.
