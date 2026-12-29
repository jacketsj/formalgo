import BlockFlow.Gen.BregGrid.ScalarPrecision

/-! Polynomial envelopes for the explicit scalar precision factors.
A single positive scale bounds parameter magnitudes and the inverses
of all denominator margins. These bounds let the driver choose a grid
and bisection count of logarithmic bit length. -/

namespace BlockFlow.Gen.BregGrid.EquationParams

/-- All coefficients and margins are bounded using the common scale M. -/
structure PrecisionBounds (p : EquationParams) (T d alpha r M : ℝ) : Prop where
  scale : 1 ≤ M
  T_nonneg : 0 ≤ T
  T_le : T ≤ M
  A : |p.A| ≤ M
  B : |p.B| ≤ M
  h : |p.h| ≤ M
  d_pos : 0 < d
  r_pos : 0 < r
  alpha_pos : 0 < alpha
  d_inv : 1 / d ≤ M
  r_inv : 1 / r ≤ M
  alpha_inv : 1 / alpha ≤ M

variable {p : EquationParams} {T d alpha r M : ℝ}

private theorem one_le_power (h : 1 ≤ M) (n : Nat) : 1 ≤ M ^ n := one_le_pow₀ h

private theorem power_mono (h : 1 ≤ M) {a b : Nat} (hab : a ≤ b) : M ^ a ≤ M ^ b :=
  pow_le_pow_right₀ h hab

theorem PrecisionBounds.lip_le (h : p.PrecisionBounds T d alpha r M) : p.lip d r ≤ 2 * M ^ 5 := by
  have hd := h.d_pos
  have hr := h.r_pos
  have hM := h.scale
  have ht : |p.B| * |p.h| / (r * d * d) ≤ M ^ 5 := by
    calc
      _ = |p.B| * |p.h| * (1 / r) * (1 / d) * (1 / d) := by field_simp
      _ ≤ M * M * M * M * M := by
        gcongr <;> first | exact h.B | exact h.h | exact h.r_inv | exact h.d_inv
      _ = _ := by ring
  unfold lip
  linarith [one_le_power h.scale 5]

theorem PrecisionBounds.evalFactor_le (h : p.PrecisionBounds T d alpha r M) :
    p.evalFactor T d r ≤ 8 * M ^ 5 := by
  have hd := h.d_pos
  have hr := h.r_pos
  have hM := h.scale
  have hT := h.T_nonneg
  have hterm : |p.B| * T / (d * d) ≤ M ^ 4 := by
    calc
      _ = |p.B| * T * (1 / d) * (1 / d) := by field_simp
      _ ≤ M * M * M * M := by
        gcongr <;> first | exact h.B | exact h.T_le | exact h.d_inv
      _ = _ := by ring
  have hsum : 1 + 1 / d + |p.B| * T / (d * d) ≤ 3 * M ^ 4 := by
    have hm : M ≤ M ^ 4 := by simpa using power_mono hM (show 1 ≤ 4 by decide)
    linarith [h.d_inv, one_le_power hM 4]
  have h₁ : (1 + 1 / d + |p.B| * T / (d * d)) / r ≤ 3 * M ^ 5 := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ (3 * M ^ 4) * M := by gcongr; exact h.r_inv
      _ = _ := by ring
  have hterm' : |p.B| / d ≤ M ^ 2 := by
    rw [div_eq_mul_one_div]
    simpa [pow_two] using mul_le_mul h.B h.d_inv (by positivity) (by linarith)
  have hsum' : |p.A| + |p.B| / d ≤ 2 * M ^ 2 := by
    have hm : M ≤ M ^ 2 := by simpa using power_mono hM (show 1 ≤ 2 by decide)
    linarith [h.A]
  have h₂ : (|p.A| + |p.B| / d) / (r * r) ≤ 2 * M ^ 4 := by
    calc
      _ = (|p.A| + |p.B| / d) * (1 / r) * (1 / r) := by field_simp
      _ ≤ (2 * M ^ 2) * M * M := by gcongr <;> exact h.r_inv
      _ = _ := by ring
  unfold evalFactor
  linarith [power_mono hM (show 4 ≤ 5 by decide),one_le_power hM 5]

theorem PrecisionBounds.alpha_sq_inv_le (h : p.PrecisionBounds T d alpha r M) :
    1 / (alpha * alpha) ≤ M ^ 2 := by
  calc
    _ = (1 / alpha) * (1 / alpha) := by ring
    _ ≤ M * M := mul_le_mul h.alpha_inv h.alpha_inv (by positivity [h.alpha_pos])
      (by linarith [h.scale])
    _ = _ := by ring

theorem PrecisionBounds.precisionFactor_le (h : p.PrecisionBounds T d alpha r M) :
    p.precisionFactor T d alpha r ≤ 14 * M ^ 7 := by
  have hM := h.scale
  have ha := h.alpha_pos
  have hterm : 2 + 1 / (alpha * alpha) ≤ 3 * M ^ 2 := by
    linarith [h.alpha_sq_inv_le,one_le_power hM 2]
  have hprod : p.lip d r * (2 + 1 / (alpha * alpha)) ≤ 6 * M ^ 7 := by
    calc
      _ ≤ (2 * M ^ 5) * (3 * M ^ 2) := by gcongr; exact h.lip_le
      _ = _ := by ring
  unfold precisionFactor
  linarith [h.evalFactor_le,power_mono hM (show 5 ≤ 7 by decide)]

theorem PrecisionBounds.bisFactor_le (h : p.PrecisionBounds T d alpha r M) :
    4 * p.lip d r * T ≤ 8 * M ^ 6 := by
  have hM := h.scale
  have hT := h.T_nonneg
  calc
    _ ≤ 4 * (2 * M ^ 5) * M := by gcongr <;> first | exact h.lip_le | exact h.T_le
    _ = _ := by ring

theorem PrecisionBounds.lowerFactor_le (h : p.PrecisionBounds T d alpha r M) :
    p.h * (1 + 1 / (alpha * alpha)) ≤ 2 * M ^ 3 := by
  have hM := h.scale
  have ha := h.alpha_pos
  have hh := (le_abs_self _).trans h.h
  have hsum : 1 + 1 / (alpha * alpha) ≤ 2 * M ^ 2 := by
    linarith [h.alpha_sq_inv_le,one_le_power hM 2]
  calc
    _ ≤ M * (1 + 1 / (alpha * alpha)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ M * (2 * M ^ 2) := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = _ := by ring

end BlockFlow.Gen.BregGrid.EquationParams
