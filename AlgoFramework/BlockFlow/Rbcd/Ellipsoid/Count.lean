import BlockFlow.Rbcd.Ellipsoid.Iterate
import BlockFlow.Rbcd.Ellipsoid.Retained

/-! # Number of exact central cuts

An initial determinant at most R^d and a retained ball of radius r
bound the number of cuts by 2d(d+1) log(R/r). The assumption on the
determinant is an equality for a starting ball of radius R.
-/
namespace BlockFlow.Rbcd.Ellipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- Sketch: Compare the retained ball volume with the iterated upper
-- bound, take logarithms and isolate the count.
theorem cut_bound (hd : 2 ≤ Module.finrank ℝ E)
    (c : ℕ → E) (Q : ℕ → E →ₗ[ℝ] E) {x : E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (h₀ : Metric.closedBall x r ⊆ ellipsoid (c 0) (Q 0))
    (hv : |LinearMap.det (Q 0)| ≤ R ^ Module.finrank ℝ E)
    (k : ℕ)
    (hs : ∀ i < k, Step (Metric.closedBall x r) (c i) (Q i) (c (i + 1)) (Q (i + 1))) :
    (k : ℝ) ≤ 2 * (Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 1 : ℝ) * Real.log (R / r) := by
  obtain ⟨hin, hdet⟩ := iterate hd c Q h₀ k hs
  have hu := (retained_det hr hin).trans
    (hdet.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le))
  have hl := Real.log_le_log (pow_pos hr _) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hR _).ne', Real.log_exp,
    Real.log_pow, Real.log_pow] at hl
  rw [Real.log_div hR.ne' hr.ne']
  field_simp at hl
  linarith

end BlockFlow.Rbcd.Ellipsoid
