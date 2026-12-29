import BlockFlow.Ipm.Driver.ScalarMagnitude
import BlockFlow.Rbcd.Budget.Accuracy

/-!
# L5: the solver gap tolerance is inverse polynomial

Paper §5.2, "Stopping". The scalar solver's accuracy is the square
of a common distance target, divided by the response scale. The
local radius and Lipschitz estimates, together with the chosen
residual tolerance, ensure an explicit inverse-polynomial gap.
This affects only the logarithmic contraction count.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget

variable {S : SaddleSystem} (a : ScalarData S)

/-- The gap tolerance used in scalarPlan. -/
noncomputable def scalarGapTolerance (U s eta Bmin Bmax : ℝ) : ℝ :=
  accuracy (a.priceBound (cutoff U)) (a.radius U s Bmin Bmax) eta
    (a.lipschitz U s Bmin Bmax) s

/-- The scalar-plan gap tolerance is at least B^(-23k-1081). -/
-- Sketch: The distance threshold is ≥B^(-11k-496), since the local
-- radius is ≥B^(-3k-105), η≥B^(-5k-201), and the residual
-- multiplier is ≤B^(6k+295). Square this distance and divide by
-- 2(1+Y)≤B^(k+89).
theorem scalar_gap_lower {B U s eta Bmin Bmax : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hU : 1 ≤ U) (hUB : U ≤ B ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hs : 0 ≤ s) (hsB : s ≤ B ^ (k + 2))
    (hhlo : 1 / B ^ 85 ≤ a.h) (hhhi : a.h ≤ 15)
    (hmin : 1 / B ^ (k + 10) ≤ Bmin)
    (hmax : 0 ≤ Bmax) (hmaxB : Bmax ≤ B ^ 87)
    (heta : 1 / B ^ (5 * k + 201) ≤ eta) :
    1 / B ^ (23 * k + 1081) ≤ scalarGapTolerance a U s eta Bmin Bmax := by
  let Y := a.priceBound (cutoff U)
  let F := a.lipschitz U s Bmin Bmax
  let r := a.radius U s Bmin Bmax
  let d := distance r eta F s
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hY := scalar_priceBound_power a hB hU hUB hdim hhlo
  have hY0 : 0 ≤ Y :=
    (a.responseBound_nonneg _).trans (a.responseBound_le_priceBound _)
  have hreg := scalar_regularity_sizes a hB hU hUB hs hsB hmin hmax hmaxB hhhi
  have hF0 : 0 ≤ F := by
    unfold F ScalarData.lipschitz
    exact div_nonneg (mul_nonneg hmax a.h_pos.le) (sq_nonneg _)
  have htwo : (2 : ℝ) ≤ B ^ (6 * k + 293) :=
    hB.trans (by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 6 * k + 293 by omega))
  have hs' := hsB.trans (pow_le_pow_right₀ hB1 (show k + 2 ≤ 6 * k + 293 by omega))
  have hden : 2 + F + s ≤ B ^ (6 * k + 295) := calc
    _ ≤ B ^ (6 * k + 293) * 3 := by linarith only [htwo, hreg.2, hs']
    _ ≤ B ^ (6 * k + 293) * B ^ 2 := mul_le_mul_of_nonneg_left
      (constant_le_power hB (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]
  have hdist : 1 / B ^ (11 * k + 496) ≤ d := by
    unfold d distance
    refine le_min ?_ ?_
    · exact (inv_power_le_of_le hB (show 3 * k + 105 ≤ 11 * k + 496 by omega)).trans hreg.1
    · rw [show 11 * k + 496 = (5 * k + 201) + (6 * k + 295) by omega]
      exact div_ge_inv_power hB0 (by linarith) heta hden
  have hdsq : 1 / B ^ (22 * k + 992) ≤ d ^ 2 := calc
    _ = (1 / B ^ (11 * k + 496)) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul]
      rw [show (11 * k + 496) * 2 = 22 * k + 992 by omega]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hdist _
  have hYden : 2 * (1 + Y) ≤ B ^ (k + 89) := by
    have hone : 1 ≤ B ^ (k + 87) := one_le_pow₀ hB1
    calc
      _ ≤ B ^ (k + 87) * 4 := by linarith only [hY, hone]
      _ ≤ B ^ (k + 87) * B ^ 2 := mul_le_mul_of_nonneg_left
        (constant_le_power hB (by norm_num)) (by positivity)
      _ = _ := by rw [← pow_add]
  unfold scalarGapTolerance accuracy
  refine le_min ?_ ?_
  · exact div_le_one (pow_pos hB0 _) |>.mpr (one_le_pow₀ hB1)
  · rw [show 23 * k + 1081 = (22 * k + 992) + (k + 89) by omega]
    exact div_ge_inv_power hB0 (by linarith : 0 < 2 * (1 + Y)) hdsq hYden

end BlockFlow.Ipm.Driver
