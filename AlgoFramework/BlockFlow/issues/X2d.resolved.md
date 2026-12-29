# X2d issue: `aux_direct` is false without nonnegativity of `sw` and `tw`

Declaration:
`BlockFlow.Approx.aux_direct` in `AlgoFramework/BlockFlow/Approx/AuxDirect.lean`.

Statement as frozen has hypotheses only
`hc : ∀ e, 0 < c e`, `hγ0 : 0 < γ`, `hK : 0 ≤ K`, `hrA`, `hr`.
It does **not** assume `∀ v, 0 ≤ sw v` or `∀ v, 0 ≤ tw v`.

Reason:
`Routable` requires `∀ e, |f e| ≤ α * c e` for every edge of the auxiliary graph,
including the `s`-edge and `t`-edge incident to every `v ∈ A`. Their capacities in
`auxCap` are exactly `sw v` and `tw v`. If either is negative and `K / γ > 0`,
then even the zero flow cannot satisfy `0 = |0| ≤ (K / γ) * sw v < 0`.

Concrete counterexample:
- `n = 1`, `m = 0`, `G : Digraph 1 0` (any; there are no edges), `c` the empty function.
- `Ptop := fun _ => 0`, `A := Finset.univ`, `γ := 1`, `K := 1`.
- `sw := fun _ => -1`, `tw := fun _ => 0`.
- `r := fun _ => 0`.

Then `hc` is vacuous, `hγ0` and `hK` hold, `hrA` is vacuous (`v ∉ A` is impossible),
and `hr` holds because `degIn G c (CrossP G Ptop) v = 0` (there are no edges).
The target demand is identically zero.

However, the `s`-edge (`e` at index `1` of `Fin 3`) has
`auxCap G c Ptop A γ sw tw e = sw 0 = -1`.
Any candidate flow `f` must satisfy
`|f e| ≤ (1 / 1) * (-1) = -1`, which is impossible since `|f e| ≥ 0`.

Smallest fix:
Add `(hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)` to the hypotheses of `aux_direct`
(the same nonnegativity hypotheses already present in `aux_terminals` and the
assembly theorem). With nonnegative terminal capacities, sending `r v` on each
`x`–`v` edge and `0` on all other edges proves the statement.
