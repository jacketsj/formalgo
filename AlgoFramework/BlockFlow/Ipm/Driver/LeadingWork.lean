import BlockFlow.Ipm.Driver.TrialCaps

/-!
# L5: the near-linear leading trial factor

Paper §5.2. Keep the actual solver dependence on U, sparse row
overlap, conditioning and the logarithmic contraction count.
Substitute the bound on U and the chosen ℓ. The resulting leading
iteration count is linear in n+m, with explicit factors
(overlap+1)²(q+1)L/√ε and five powers of the input logarithm.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Rbcd.Budget

/-- The constant in the explicit near-linear K estimate, where k is
a fixed polynomial exponent for the oracle quality and overlap. -/
def iterationConstant (k : ℕ) : ℝ :=
  20000 * 220000 * 1244 * 8 * ((k : ℝ) + 115) ^ 4 * (24 * k + 1106)

/-- Substitute the sparse dimension and conditioning bounds into the
leading trial estimate. -/
-- Sketch: U≤1244·size·(overlap+1)·ℓ and
-- rate≤220000(overlap+1)U. Use α≤8(q+1)L/√ε and
-- ℓ≤(k+115)scaleBits R; collect the factors.
theorem leading_iteration_nearlinear {R U size overlap q L ε α ell K : ℝ} {k : ℕ}
    (hU0 : 0 ≤ U) (hsize0 : 0 ≤ size) (hoverlap : 0 ≤ overlap)
    (hq : 0 ≤ q) (hL : 0 ≤ L) (hε : 0 < ε)
    (hell : 1 ≤ ell) (hellLog : ell ≤ ((k : ℝ) + 115) * scaleBits R)
    (hU : U ≤ (19 * overlap + 1200 * ell + 25) * size)
    (hα0 : 0 ≤ α) (hα : α ≤ 8 * (q + 1) * (L / Real.sqrt ε))
    (hK : K ≤ 20000 * rate U (2 * overlap + 1) * α * ell ^ 3 *
      ((24 * k + 1106) * scaleBits R : ℕ)) :
    K ≤ iterationConstant k * size * (overlap + 1) ^ 2 * (q + 1) *
      (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 5 := by
  have hell0 : 0 ≤ ell := by linarith
  have hUcoef : 19 * overlap + 1200 * ell + 25 ≤ 1244 * (overlap + 1) * ell := by
    nlinarith [mul_nonneg hoverlap (sub_nonneg.mpr hell)]
  have hU' : U ≤ 1244 * size * (overlap + 1) * ell := calc
    _ ≤ (19 * overlap + 1200 * ell + 25) * size := hU
    _ ≤ 1244 * (overlap + 1) * ell * size := mul_le_mul_of_nonneg_right hUcoef hsize0
    _ = _ := by ring
  have hrate : rate U (2 * overlap + 1) ≤ 220000 * (overlap + 1) * U := by
    unfold rate
    apply mul_le_mul_of_nonneg_right _ hU0
    linarith
  have hrate' : rate U (2 * overlap + 1) ≤
      220000 * 1244 * size * (overlap + 1) ^ 2 * ell := calc
    _ ≤ 220000 * (overlap + 1) * U := hrate
    _ ≤ 220000 * (overlap + 1) * (1244 * size * (overlap + 1) * ell) :=
      mul_le_mul_of_nonneg_left hU' (by positivity)
    _ = _ := by ring
  have hrate0 : 0 ≤ rate U (2 * overlap + 1) := by unfold rate; positivity
  have hK' := hK
  push_cast at hK'
  have hell4 : ell ^ 4 ≤ (((k : ℝ) + 115) * scaleBits R) ^ 4 :=
    pow_le_pow_left₀ hell0 hellLog _
  calc
    K ≤ 20000 * rate U (2 * overlap + 1) * α * ell ^ 3 *
        ((24 * (k : ℝ) + 1106) * scaleBits R) := hK'
    _ ≤ 20000 * (220000 * 1244 * size * (overlap + 1) ^ 2 * ell) *
        (8 * (q + 1) * (L / Real.sqrt ε)) * ell ^ 3 *
        ((24 * (k : ℝ) + 1106) * scaleBits R) := by
      gcongr
    _ = 20000 * 220000 * 1244 * 8 * size * (overlap + 1) ^ 2 * (q + 1) *
        (L / Real.sqrt ε) * ell ^ 4 * ((24 * (k : ℝ) + 1106) * scaleBits R) := by ring
    _ ≤ 20000 * 220000 * 1244 * 8 * size * (overlap + 1) ^ 2 * (q + 1) *
        (L / Real.sqrt ε) * (((k : ℝ) + 115) * scaleBits R) ^ 4 *
          ((24 * (k : ℝ) + 1106) * scaleBits R) := by gcongr
    _ = _ := by unfold iterationConstant; ring

end BlockFlow.Ipm.Driver
