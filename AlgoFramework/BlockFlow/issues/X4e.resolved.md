# X4e issue: `round_cut` is false without bounding `d(A ∖ Ap)`

## Declaration

`BlockFlow.Approx.round_cut` in
`AlgoFramework/BlockFlow/Approx/CMGRound.lean` (conjunct 2):

```lean
cutDemand (dW G c Ptop A) (trimB A S) ≤ 0.6 * cutDemand (dW G c Ptop A) A
```

under only `RoundSetting G c Ptop A Ap Ar ε φ S f` and
`hhalf : cutDemand (dW G c Ptop A) Ap / 2 ≤ cutDemand (dW G c Ptop A) Ar`.

## Counterexample

Take `n = 2`, `m = 1`, `G.tail 0 = 0`, `G.head 0 = 1`, `c 0 = 1`,
`Ptop := fun _ => 0`, `A = {0}`, `Ap = ∅`, `Ar = ∅`, `ε = 1 / 18`,
`φ = 1`.

* `dW G c Ptop A 0 = 1` (the edge `0 → 1` crosses `A`), while
  `dW G c Ptop A 1 = 0`; hence
  `cutDemand (dW G c Ptop A) A = 1`.
* `hhalf` holds trivially since both `Ap` and `Ar` are empty.
* Let `S = Finset.univ.erase (Fin.natAdd 2 2)` (i.e. all vertices of the
  auxiliary graph except the terminal `t`), and let `f = 0`.
  The only auxiliary edges crossing `S` are the `t`-edges. Because `Ar = ∅`,
  their capacities are `0`. Thus `FairPair (auxGraph G) ... S f` holds with
  `f = 0`.
* Then `trimB A S = A = {0}`, so
  `cutDemand (dW G c Ptop A) (trimB A S) = 1`, while
  `0.6 * cutDemand (dW G c Ptop A) A = 0.6`.
  Therefore `1 ≤ 0.6` is false.

## Reason

The paper's proof bounds
`d(S_t) ≤ d(S_t ∩ Ar) + d(Ap ∖ Ar)`, implicitly using
`S_t ⊆ Ap`. In the formal statement `RoundSetting` only assumes
`Ap ⊆ A` and `Ar ⊆ Ap`; the set `trimB A S` can contain vertices in
`A ∖ Ap`, on which `dW` may be positive. The `t`-edge bound only controls
`d(S_t ∩ Ar)`, so vertices of `S_t` outside `Ar` (and in particular outside
`Ap`) are uncontrolled.

## Smallest fix

Add to `round_cut` (or to `RoundSetting`) a hypothesis ensuring that the
round set has no mass outside `Ap`, for example

```lean
(hzero : cutDemand (dW G c Ptop A) (A \ Ap) = 0)
```

or the direct containment hypothesis

```lean
(hBAp : trimB A S ⊆ Ap)
```

With either hypothesis, the intended bound follows from
`d(trimB A S ∩ Ar) ≤ (1+ε)^2 / 12 * d(A) ≤ d(A)/10` and
`d(Ap ∖ Ar) ≤ d(Ap)/2 ≤ d(A)/2`.

(Also `round_cut` conjunct 1 is unaffected; `round_flow` was not checked
further after this false statement was found.)
