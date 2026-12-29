# R5i issue: `drift_inexact` is false as stated

## Declaration

`AlgoFramework/BlockFlow/Rbcd/Inexact.lean`:

```lean
theorem drift_inexact
    ...
    (hclose : ∀ i, ∑ c with S.blk c = i, |resp' i c - resp i c| ≤ ε)
    {B' : ℝ} (hB'pos : 0 < B') (hB' : S.totalRate r v ≤ B') {D : ℕ} [NeZero D] :
    (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
        S.lyap rs vs (S.sampledStep resp' B' D r v x).1 (S.sampledStep resp' B' D r v x).2) ≤
      (1 - S.mu / B') * S.lyap rs vs r v +
        (1 / D) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 +
          S.lyap rs vs r v) + lam Y s * ε := by
```

The hypothesis `hclose` is vacuous when `S.q = 0`, so it does not force `0 ≤ ε`.
There is no `hε : 0 ≤ ε` hypothesis (unlike `trial_tail_inexact`, which has one),
and the right-hand side contains the unconstrained term `lam Y s * ε`.

## Counterexample

Take the system with `S.N = 0`, `S.p = 0`, `S.q = 0`, `S.mu = 1`, and all
functions on `Fin 0` defined by empty elimination. All structure fields hold:
column sums, `lo_neg`, `F_local` and `F_mono` are vacuous or sums over `Fin 0`
equal `0`.

Take the unique (empty) `r, v, rs, vs : Fin 0 → ℝ`, any `resp, resp'`, and

- `Y = 1`, `s = 0`, `ε = -1`, `D = 1`, `B' = 1`.

All hypotheses hold:

- `hresp`, `hoff`, `hrs`, `hvs`, `hb`, `hb'`, `hv`, `hv'` are vacuous;
- `hs` is vacuous;
- `hY : 0 ≤ 1`, `hs0 : 0 ≤ 0`;
- `hclose` is vacuous because there is no `i : Fin 0`;
- `S.totalRate r v = 0 ≤ 1 = B'` and `0 < B'`.

All `Fin 0` vectors have `S.lyap rs vs r v = 0` (both sums in the Bregman
divergences are over `Fin 0`), so the left-hand side is

```text
∑ x : Fin 1, (1 : ℝ) * 0 = 0.
```

Meanwhile `1 - S.mu / B' = 0`, the option sum is over `Fin (0 + 0) = Fin 0`, and

```text
lam 1 0 = 4 * 1 * (1 + (1 + 1) * 0) = 4,
```

so the right-hand side equals

```text
0 + 0 + 4 * (-1) = -4.
```

Thus the conclusion would be `0 ≤ -4`, which is false.

## Smallest fix

Add the missing nonnegativity hypothesis `(hε : 0 ≤ ε)` to `drift_inexact`
(mirroring `trial_tail_inexact`). With `0 ≤ ε`, the pointwise perturbation bound
for block selections gives `lam Y s * ∑_{blk c = i} |resp' i c - resp i c| ≤
lam Y s * ε`, and the result follows by comparison with `S.drift`. Alternatively,
replace the hypothesis `hclose` by `∀ i, ∑ ... ≤ max 0 ε`, or replace the final
term `lam Y s * ε` by `lam Y s * max 0 ε`; adding `hε` is the cleanest fix and
does not change the theorem's intended use in `trial_tail_inexact`.
