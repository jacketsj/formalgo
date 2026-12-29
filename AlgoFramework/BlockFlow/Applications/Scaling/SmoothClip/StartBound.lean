import BlockFlow.Applications.Scaling.SmoothClip.Basic

/-! # Polynomial initial trial cost

Quadratic clipping removes any need for a bound exponential in
the exponent when the normalized base values are bounded.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

variable {ι : Type*} [Fintype ι]

theorem total_growth (p : ℕ) {r M : ℝ} (hr : 0 < r)
    (_hM : 0 ≤ M) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hbound : ∀ i, x i / r ≤ M) :
    total p r x ≤ Fintype.card ι * (1 + (p : ℝ)*M + coef p/2*M^2) := by
  unfold total
  have h (i : ι) : clip p (x i/r) ≤ 1+(p : ℝ)*M+coef p/2*M^2 := by
    have ht : 0 ≤ x i/r := div_nonneg (hx i) hr.le
    have hsq := pow_le_pow_left₀ ht (hbound i) 2
    have hp := mul_le_mul_of_nonneg_left (hbound i) (Nat.cast_nonneg (α := ℝ) p)
    have hc := mul_le_mul_of_nonneg_left hsq (by positivity [coef_nonneg p] : 0 ≤ coef p/2)
    exact (growth p ht).trans (by linarith)
  calc
    _ ≤ ∑ _ : ι, (1+(p : ℝ)*M+coef p/2*M^2) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end BlockFlow.Applications.Scaling.SmoothClip
