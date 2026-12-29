# X2c issue: `aux_contract` is false as stated

Declaration: `BlockFlow.Approx.aux_contract` in `AlgoFramework/BlockFlow/Approx/AuxContract.lean`.

## Reason

The frozen statement quantifies `sw tw : Fin n → ℝ` with no nonnegativity hypothesis.
In `auxCap`, for `v ∈ A` the `s`- and `t`-edge capacities are `sw v` and `tw v`, which may be
negative. `Routable` requires the bound `|f e| ≤ α * c e` on **every** edge, including an unused
edge of negative capacity. Since `α = κ' / γ ≥ 0`, such an edge cannot admit any flow value:
`|f e| ≥ 0 > α * c e`.

## Counterexample

Take `n = 1`, `m = 0`, `G` the one-vertex empty digraph, `c` the empty capacity function,
`A = univ = {0}`, `Ptop = fun _ => 0`, `γ = 1`, `κ' = 1`, `d = fun _ => 0`, and
`sw = fun _ => -1`, `tw = fun _ => 0`.

- `hc` holds vacuously (`Fin 0` has no elements).
- `hd : Routable G c d 1` holds with `f = Fin.elim0`: all inflows are sums over the empty
  edge set, hence `0 = d 0`, and the edge bound is vacuous.
- The `s`-edge of `auxGraph G` (the edge from `natAdd n 1` to `castAdd 3 0`) has capacity
  `auxCap G c Ptop A γ sw tw = sw 0 = -1`.
- If `Routable (auxGraph G) (auxCap …) … (κ'/γ)` held, with witness `f'`, then on this edge
  `|f' e| ≤ (1 / 1) * (-1) = -1`, contradicting `|f' e| ≥ 0`.

Thus `aux_contract` has no proof in the current frozen statement.

## Smallest fix

Add nonnegativity hypotheses on the terminal capacities, e.g.

```lean
(hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
```

(or require `0 ≤ sw v` and `0 ≤ tw v` for `v ∈ A`). With these assumptions, unused `s`/`t`-edges
have nonnegative capacity and the contraction proof from the sketch goes through. An alternative
would be to clip the capacities in `auxCap` with `max _ 0`, but that changes the frozen definition
and the intended weighting semantics.
