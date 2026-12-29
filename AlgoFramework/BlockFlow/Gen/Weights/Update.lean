import Mathlib

/-!
# L1: bounded multiplicative updates

A signed payoff lies in [−1,1]. A response whose weighted payoff is
nonpositive cannot increase the total weight. The logarithm of each
individual weight accumulates its own payoff with quadratic loss.
Only multiplication and addition occur in the update.
-/

namespace BlockFlow.Gen.Weights

variable {I : Type} {ρ : ℝ} {w g : I → ℝ}

/-- One linear multiplicative update with learning rate ρ. -/
noncomputable def update (ρ : ℝ) (w g : I → ℝ) (i : I) : ℝ :=
  w i * (1 + ρ * g i)

-- Sketch: The multiplier is at least one half.
theorem factor_pos (hρ : 0 < ρ) (hr : ρ ≤ 1 / 2) {x : ℝ} (hx : |x| ≤ 1) :
    0 < 1 + ρ * x := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hρ.le
  linarith

-- Sketch: Multiply two positive factors.
theorem update_pos (hρ : 0 < ρ) (hr : ρ ≤ 1 / 2) (hw : ∀ i, 0 < w i)
    (hg : ∀ i, |g i| ≤ 1) (i : I) : 0 < update ρ w g i :=
  mul_pos (hw i) (factor_pos hρ hr (hg i))

-- Sketch: Expand the new sum. Its change is ρ times the weighted payoff.
theorem mass_le [Fintype I] (hρ : 0 < ρ) (h : ∑ i, w i * g i ≤ 0) :
    ∑ i, update ρ w g i ≤ ∑ i, w i := by
  calc
    _ = (∑ i, w i) + ρ * ∑ i, w i * g i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by unfold update; ring)
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hρ.le h)

-- Sketch: Apply log y ≤ y−1 to y=1/(1+t). The resulting loss
-- t²/(1+t) is at most 2ρ² whenever |t|≤ρ≤1/2.
theorem log_factor (hr : ρ ≤ 1 / 2) {t : ℝ} (ht : |t| ≤ ρ) :
    t - 2 * ρ ^ 2 ≤ Real.log (1 + t) := by
  have hlo : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have hp : 0 < 1 + t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have hsq : t ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  have hbound : (1 + t)⁻¹ ≤ 1 - t + 2 * ρ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hlo (sq_nonneg ρ)]
  linarith

-- Sketch: Take logarithms and apply the multiplier estimate.
theorem log_update (hρ : 0 < ρ) (hr : ρ ≤ 1 / 2) (hw : ∀ i, 0 < w i)
    (hg : ∀ i, |g i| ≤ 1) (i : I) :
    Real.log (w i) + ρ * g i - 2 * ρ ^ 2 ≤ Real.log (update ρ w g i) := by
  rw [update, Real.log_mul (hw i).ne' (factor_pos hρ hr (hg i)).ne', add_sub_assoc]
  exact add_le_add_right (log_factor hr (by
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (hg i))) _

end BlockFlow.Gen.Weights
