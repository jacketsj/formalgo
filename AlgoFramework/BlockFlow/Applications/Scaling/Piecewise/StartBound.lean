import BlockFlow.Applications.Scaling.Clip

/-! # Linear initial trial bound

At a scale where the normalized base values are bounded by M,
the sum of the tangent-clipped powers grows linearly in both M
and the exponent. This is the same trial tested by scale search.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

variable {ι : Type*} [Fintype ι]

theorem trial_growth (p : ℕ) {r M : ℝ} (hr : 0 < r)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hbound : ∀ i, x i / r ≤ M) :
    trial p r x ≤ Fintype.card ι * (1 + (p : ℝ) * M) := by
  unfold trial
  calc
    _ ≤ ∑ _ : ι, (1 + (p : ℝ) * M) := Finset.sum_le_sum fun i _ =>
      (growth p (div_nonneg (hx i) hr.le)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hbound i) (Nat.cast_nonneg p)) 1)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end BlockFlow.Applications.Scaling.Piecewise
