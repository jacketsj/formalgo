import BlockFlow.Ipm.Driver.GridExitSize

/-!
# Absolute flow and certificate room for any spanning forest

At the chosen precision ξ=B⁻⁸², the absolute blend error is
at most 12 B ξ. A forest correction amplifies this absolute
error by at most m+1, irrespective of weights. Comparing two
such repairs, one of a rounded blend, gives an error bounded
by (m+1)(24 B ξ + η) ≤ B⁻⁷³. This error fits both the retained
strict margin and the certificate allowance, so the rounded
linear exit does not need a maximum-weight forest.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen

variable {I : BlockInstance}

/-- Uniform flow perturbation allowance comparing two forest
repairs of the original and rounded blends. -/
noncomputable def spanningExitError (I : BlockInstance) (R : ℝ) : ℝ :=
  ((I.m : ℝ) + 1) * (24 * dyadicScale R * precision R + exitGridError R)

/-- Absolute perturbation under the chosen precision is tiny
even for arbitrary spanning forests. -/
-- Sketch: Bound 24 by B⁵, the rounded error by B⁻⁷⁶,
-- absorb their sum into B⁻⁷⁵, and use m+1≤B².
theorem spanning_exit_error_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) :
    spanningExitError I R ≤ 1 / dyadicScale R ^ 73 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hB1 : 1 ≤ B := by linarith [hB.two_le]
  have hm : (I.m : ℝ) + 1 ≤ B ^ 2 := by nlinarith [hB.two_le, hB.edges_le]
  have h24 : (24 : ℝ) ≤ B ^ 5 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 5
    norm_num at hh
    linarith
  have hblend : 24 * B * (1 / B ^ 82) ≤ 1 / B ^ 76 := calc
    _ ≤ B ^ 5 * B * (1 / B ^ 82) := by gcongr
    _ = _ := by field_simp
  have hgrid : (1 : ℝ) / B ^ 100 ≤ 1 / B ^ 76 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by decide))
  have hsum : 24 * B * (1 / B ^ 82) + 1 / B ^ 100 ≤ 1 / B ^ 75 := calc
    _ ≤ 2 / B ^ 76 := by
      rw [show 2 / B ^ 76 = 1 / B ^ 76 + 1 / B ^ 76 by ring]
      exact add_le_add hblend hgrid
    _ ≤ B / B ^ 76 := div_le_div_of_nonneg_right hB.two_le (pow_nonneg hB0.le _)
    _ = _ := by field_simp
  rw [spanningExitError, exitGridError_eq]
  change ((I.m : ℝ) + 1) * (24 * B * (1 / B ^ 82) + 1 / B ^ 100) ≤ 1 / B ^ 73
  calc
    _ ≤ B ^ 2 * (1 / B ^ 75) := by gcongr
    _ = _ := by field_simp

/-- The arbitrary-forest perturbation preserves the original
uniform exit margin. -/
-- Sketch: Both the required margin and absolute perturbation
-- fit within 1/(4B¹⁶), half the reference margin.
theorem spanning_exit_margin_room {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) :
    exitMargin R + spanningExitError I R ≤ 1 / (2 * gridExitScale R) := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hB1 : 1 ≤ B := by linarith [hB.two_le]
  have hsmall : exitMargin R ≤ 1 / (4 * B ^ 16) := by
    change 1 / (2 * B ^ 18) ≤ 1 / (4 * B ^ 16)
    apply one_div_le_one_div_of_le (by positivity)
    have hh : (4 : ℝ) ≤ 2 * B ^ 2 := by nlinarith [hB.two_le]
    calc
      _ ≤ (2 * B ^ 2) * B ^ 16 := mul_le_mul_of_nonneg_right hh (pow_nonneg hB0.le _)
      _ = _ := by ring
  have hpert : spanningExitError I R ≤ 1 / (4 * B ^ 16) := by
    refine (spanning_exit_error_bound h).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have h4 : (4 : ℝ) ≤ B ^ 57 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 2
      norm_num at hh
      exact hh.trans (pow_le_pow_right₀ hB1 (by decide))
    rw [show B ^ 73 = B ^ 57 * B ^ 16 by ring]
    exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hB0.le _)
  change exitMargin R + spanningExitError I R ≤ 1 / (2 * B ^ 16)
  calc
    _ ≤ 1 / (4 * B ^ 16) + 1 / (4 * B ^ 16) := add_le_add hsmall hpert
    _ = _ := by ring

/-- The arbitrary-forest flow and rounded price perturbation
fit the additional δ/32 certificate allowance. -/
-- Sketch: Substitute the error B⁻⁷³ and gradient magnitude
-- B⁴⁸. The total bound is at most B⁻²³, below δ/32.
theorem spanning_exit_gap_room {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) :
    (I.m : ℝ) * (2 * exitGridError R * dyadicScale R +
      dyadicScale R ^ 48 * spanningExitError I R) ≤ δ / 32 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hB1 : 1 ≤ B := by linarith [hB.two_le]
  have hprice : 2 * (1 / B ^ 100) * B ≤ 1 / B ^ 98 := calc
    _ ≤ B * (1 / B ^ 100) * B := by gcongr; exact hB.two_le
    _ = _ := by field_simp
  have hflow : B ^ 48 * spanningExitError I R ≤ 1 / B ^ 25 := calc
    _ ≤ B ^ 48 * (1 / B ^ 73) :=
      mul_le_mul_of_nonneg_left (spanning_exit_error_bound h) (pow_nonneg hB0.le _)
    _ = _ := by field_simp
  have h25 : (1 : ℝ) / B ^ 98 ≤ 1 / B ^ 25 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by decide))
  have hsum : 2 * (1 / B ^ 100) * B + B ^ 48 * spanningExitError I R ≤
      2 / B ^ 25 := by
    rw [show 2 / B ^ 25 = 1 / B ^ 25 + 1 / B ^ 25 by ring]
    exact add_le_add (hprice.trans h25) hflow
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ hδ] at hδinv
  have hδlo : 1 / B ≤ δ := by rw [div_le_iff₀ hB0]; linarith
  have hpow : (32 : ℝ) ≤ B ^ 22 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 5
    norm_num at hh
    exact hh.trans (pow_le_pow_right₀ hB1 (by decide))
  rw [exitGridError_eq]
  change (I.m : ℝ) * (2 * (1 / B ^ 100) * B +
    B ^ 48 * spanningExitError I R) ≤ _
  calc
    _ ≤ B * (2 / B ^ 25) :=
      mul_le_mul hB.edges_le hsum (by
        unfold spanningExitError precision exitGridError
        positivity) hB0.le
    _ ≤ B * (B / B ^ 25) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB.two_le
        (pow_nonneg hB0.le _)) hB0.le
    _ = 1 / B ^ 23 := by field_simp
    _ ≤ (1 / B) / 32 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 23 = B * B ^ 22 by ring]
      exact mul_le_mul_of_nonneg_left hpow hB0.le
    _ ≤ _ := div_le_div_of_nonneg_right hδlo (by norm_num)

end BlockFlow.Ipm.Driver
