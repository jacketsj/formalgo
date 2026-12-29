import BlockFlow.Ipm.Nonlinear.Precision

/-! # Explicit inverse-polynomial stage accuracy

If the curvature, exact jump, objectives, multiplier ratio and
total multiplicity are all bounded by H ≥ 1, the precision
coefficient is bounded by 200 H⁴. This gives a uniform old-stage
accuracy that leaves at most one extra unit of new-stage error.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow
variable {I : BlockInstance}

-- Sketch: Each square root is at most H. The largest product has
-- four factors of H, while all remaining terms have degree ≤2.
theorem precisionCoeff_le {L M G G' ratio H : ℝ}
    (hH : 1 ≤ H) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hr0 : 0 ≤ ratio)
    (hL : L ≤ H) (hM : M ≤ H) (hG : G ≤ H) (hG' : G' ≤ H) (hr : ratio ≤ H)
    (hν : I.nu ≤ H) : precisionCoeff I L M G G' ratio ≤ 200 * H ^ 4 := by
  have hH0 : 0 ≤ H := by linarith
  have hH2 : H ≤ H ^ 2 := by nlinarith [mul_nonneg hH0 (show 0 ≤ H - 1 by linarith)]
  have h1 : Real.sqrt G ≤ H := (Real.sqrt_le_iff).mpr ⟨hH0, hG.trans hH2⟩
  have hp : G' * M ≤ H ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hG' hM hM0 hH0
  have h2 : Real.sqrt (G' * M) ≤ H := (Real.sqrt_le_iff).mpr ⟨hH0, hp⟩
  have ha : (M + 4) * ratio * 12 * L * (Real.sqrt G + 1) ≤ 120 * H ^ 4 := by
    calc
      _ ≤ (5 * H) * H * 12 * H * (2 * H) := by
        gcongr <;> linarith [Real.sqrt_nonneg G]
      _ = _ := by ring
  have hb : 24 * L * (Real.sqrt (G' * M) + M) ≤ 48 * H ^ 2 := by
    calc
      _ ≤ 24 * H * (2 * H) := by gcongr; linarith [Real.sqrt_nonneg (G' * M)]
      _ = _ := by ring
  have hh1 : H ≤ H ^ 4 := by simpa using pow_le_pow_right₀ hH (show 1 ≤ 4 by decide)
  have hh2 : H ^ 2 ≤ H ^ 4 := pow_le_pow_right₀ hH (by decide)
  unfold precisionCoeff
  linarith

-- Sketch: Divide one by the positive envelope and apply the
-- preceding bound. The same envelope is large enough for ξ≤1/20.
theorem precision_choice {L M G G' ratio H : ℝ}
    (hH : 1 ≤ H) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hr0 : 0 ≤ ratio)
    (hL : L ≤ H) (hM : M ≤ H) (hG : G ≤ H) (hG' : G' ≤ H) (hr : ratio ≤ H)
    (hν : I.nu ≤ H) :
    let ξ := 1 / (200 * H ^ 4)
    0 < ξ ∧ ξ ≤ 1 / 20 ∧ ξ * precisionCoeff I L M G G' ratio ≤ 1 := by
  have h4 : 1 ≤ H ^ 4 := one_le_pow₀ hH
  have hd : 0 < 200 * H ^ 4 := by linarith
  have hc := precisionCoeff_le hH hL0 hM0 hr0 hL hM hG hG' hr hν
  refine ⟨one_div_pos.mpr hd, (div_le_iff₀ hd).mpr (by linarith), ?_⟩
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ hd).mpr (by simpa using hc)

end BlockFlow.Ipm.Nonlinear
