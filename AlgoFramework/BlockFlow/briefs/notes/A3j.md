
## Manager note (2026-12-19): constant bump, adapt the existing proof
The statement changed only numerically: the residual factor 11 → 12 (`moveBv_le11` renamed
`moveBv_le12`, hypothesis `wres ≤ 12√(mΓ)`), and in A3b `Γ ≤ 8m` → `Γ ≤ 9m` with output
`12√(m·5Γ)` (1 + 18 + √3 + √15 ≈ 24.6 ≤ 12√5 ≈ 26.8). The file already contains your previous
complete proof for the old constants: adapt it (the numeric helper lemmas), do not restart.
