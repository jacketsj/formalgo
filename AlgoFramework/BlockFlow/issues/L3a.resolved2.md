# L3a issue: `buildDataM_within` is false as stated (missing `members` cost)

## Declaration

`AlgoFramework/BlockFlow/Impl/BuildData.lean`:

```lean
theorem buildDataM_within {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (deg : ℕ) (hdeg : ∀ v, (x.inc v).length ≤ deg) (hCost : ℕ) :
    (buildDataM x).Within (opFee hCost)
      (100 * (n + m + J + K + 1) + 20 * (deg + 2) * ∑ k, (x.cuts k).length +
        ∑ v, (x.inc v).length)
```

## Counterexample / reason

The bound accounts for `x.inc v` (via the last term) and for `x.cuts k`, but not for the
per-group residual scan over `x.members j`. In `l3a_buildDataM`,
`resLoad` is computed by `l3a_buildFinArray (fun j => l3a_resLoadVertex x zero j) ...`,
and `l3a_resLoadVertex` calls `l3a_Pmembers x z0 (x.members j)`. Each element of
`x.members j` costs one `l3a_mul` and one `l3a_add` (2 operations, fee 1 each), plus one
`l3a_sub` for the vertex itself. The statement has no hypothesis bounding
`(x.members j).length` (in particular no `IpmIn.Rep` hypothesis), and the bound does not
contain any `x.members` term.

Take `V = ℝ`, `n = 1`, `m = 1`, `J = 1`, `L = 0`, `K = 1`, and define
`x : IpmIn ℝ 1 1 1 0 1` by:

* `x.tail _ = 0`, `x.head _ = 0`, `x.group _ = 0`, `x.groupSize _ = 0`,
  `x.blockOf _ = 0`, `x.blockInv _ = 0`;
* `x.inc 0 = []` (so `deg = 0` satisfies `hdeg`);
* `x.members 0 = List.replicate D ⟨0, by omega⟩` for any `D : ℕ` (e.g. `D = 1000`);
* `x.cuts` is the unique function `Fin 0 → _` (so `∑ k, (x.cuts k).length = 0`);
* all scalar fields are arbitrary (e.g. `0`).

Then `l3a_resLoadVertex x zero 0` costs `2 * D + 1` (one mul and one add per list
element, plus the final sub). Since `l3a_buildDataM` runs this computation before producing
its answer, `buildDataM x` has total cost at least `2 * D + 1` (and the other parts are
nonnegative). On the other hand the claimed bound is

```
100 * (1 + 1 + 1 + 1 + 1) + 20 * (0 + 2) * 0 + 0 = 500.
```

For `D = 1000`, the actual cost is at least `2001 > 500`, contradicting
`buildDataM_within`.

## Smallest fix

Add the missing `members` scan cost to the bound, for example:

```lean
    (buildDataM x).Within (opFee hCost)
      (100 * (n + m + J + K + 1) + 20 * (deg + 2) * ∑ k, (x.cuts k).length +
        ∑ v, (x.inc v).length + 2 * ∑ j, (x.members j).length + J)
```

(up to harmless constant slack). Alternatively, add the `IpmIn.Rep` hypothesis
(`members` nodup and covering each group), under which
`∑ j, (x.members j).length = m` and the existing bound already suffices.
