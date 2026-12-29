import BlockFlow.Rbcd.Budget.Stopping

/-!
# L4: a Lyapunov tolerance for a local residual test

Paper §§4–5.2. The inverse Lipschitz estimate for the Bregman gap
costs a square root. Choose the distance target first, keeping it
inside the known local radius, then square to obtain the gap target.
-/

namespace BlockFlow.Rbcd.Budget

/-- A common distance threshold for the primal and dual residuals. -/
noncomputable def distance (radius η LF s : ℝ) : ℝ :=
  min radius (η / (2 + LF + s))

/-- Lyapunov gap sufficient for the residual test, capped by one. -/
noncomputable def accuracy (Y radius η LF s : ℝ) : ℝ :=
  min 1 (distance radius η LF s ^ 2 / (2 * (1 + Y)))

-- Sketch: Both distance caps are positive, and so is the denominator.
theorem accuracy_pos {Y radius η LF s : ℝ} (hY : 0 ≤ Y) (hr : 0 < radius)
    (hη : 0 < η) (hL : 0 ≤ LF) (hs : 0 ≤ s) : 0 < accuracy Y radius η LF s := by
  unfold accuracy distance
  positivity

-- Sketch: Multiply by the positive denominator and take square roots.
theorem distance_le {Y radius η LF s ζ : ℝ} (hY : 0 ≤ Y) (hr : 0 < radius)
    (hη : 0 < η) (hL : 0 ≤ LF) (hs : 0 ≤ s)
    (hζ : ζ ≤ accuracy Y radius η LF s) :
    Real.sqrt (2 * (1 + Y) * ζ) ≤ distance radius η LF s := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold distance; positivity, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (hζ.trans (min_le_right _ _))

-- Sketch: The two factors are at most 2 + LF + s since µ ≤ 1.
theorem residual_le {Y radius η LF s μ ζ : ℝ} (hY : 0 ≤ Y) (hr : 0 < radius)
    (hη : 0 < η) (hL : 0 ≤ LF) (hs : 0 ≤ s) (hμ : μ ≤ 1)
    (hζ : ζ ≤ accuracy Y radius η LF s) :
    (1 + μ) * Real.sqrt (2 * (1 + Y) * ζ) ≤ η ∧
      (LF + s + μ) * Real.sqrt (2 * (1 + Y) * ζ) ≤ η := by
  have hd := (distance_le hY hr hη hL hs hζ).trans (min_le_right _ _)
  have ht := (le_div_iff₀ (by positivity)).mp hd
  rw [mul_comm] at ht
  constructor <;> exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) ht

end BlockFlow.Rbcd.Budget
