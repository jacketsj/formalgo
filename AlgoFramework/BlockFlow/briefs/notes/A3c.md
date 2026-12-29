
## Manager note (2026-12-19): constant bump, adapt the existing proof
The statement changed only numerically: the residual factor 11 → 12 (`moveBv_le11` renamed
`moveBv_le12`, hypothesis `wres ≤ 12√(mΓ)`), and in A3b `Γ ≤ 8m` → `Γ ≤ 9m` with output
`12√(m·5Γ)` (1 + 18 + √3 + √15 ≈ 24.6 ≤ 12√5 ≈ 26.8). The file already contains your previous
complete proof for the old constants: adapt it (the numeric helper lemmas), do not restart.

## Manager note (2026-12-19, second): IpmInv residual bound is now 2√(mΓ)
`IpmInv` (Ipm/LoopState.lean) now bounds the weighted residual by `2 * √(m Γ)`. A3b: the input
residual is ≤ 2√(mΓ) (estimate 2 + 18 + 5.61 ≤ 12√5 still holds). A3c: the output residual
√(m·Γ/10) is ≤ 2√(m·Γ/10). Adapt your existing complete proof; do not restart.

## Manager note (2026-12-19, third): phase-2 center cost
`hGs` is now `G(Xs) ≤ 20m/ε` (both phases of the schedule) and the conclusion has an extra
conjunct `G(X') ≤ 40m/ε`. Use `G_le_of_J_gen` (A3h2, `Ipm/GBound2.lean`) instead of
`G_le_of_J_pf`: G(X') ≤ 20m/ε + 3m + 2Γ/10 + Pf ≤ 40m/ε. The 2√(mΓ) IpmInv change (second note)
also applies. Adapt your existing proof.
