import BlockFlow.Block.Stability

/-! # Nonlinear tolerance for a corrected exit

The curvature bound controls the weighted gradient change by the
Bregman divergence. This yields an explicit sufficient condition for
the original certificate test after correcting flows and prices.
-/
namespace BlockFlow.BlockInstance

open Gen.Curvature Finset

variable {I : BlockInstance} {f g : Fin I.m → ℝ} {p q : Fin I.n → ℝ}
  {L R τ ε δ : ℝ}

/-- Error due solely to changes of the marginal costs. The ratio R bounds
the available capacity of each group divided by its reference load. -/
noncomputable def gradientBudget (I : BlockInstance) (L R : ℝ) (f g : Fin I.m → ℝ) :=
  let D := bregman I.totalCost (I.load f) (I.load g)
  R * (12 * L * (Real.sqrt (I.objective f * D) + D))

-- Sketch: Trade capacity for reference load, then apply Lemma 3.2.
theorem nonlinear_gap (hc : I.SmoothCosts L) (hf : I.StrictlyFeasible f)
    (hg : I.StrictlyFeasible g) (hR : 0 ≤ R) (hr : ∀ j, I.P I.cap j ≤ R * I.load f j)
    (p q : Fin I.n → ℝ) :
    I.objective g - I.lowerBound g q ≤ I.objective f - I.lowerBound f p +
      I.motion f g p q + I.gradientBudget L R f g := by
  apply (gap_change hg.feasible f p q).trans
  apply add_le_add le_rfl
  have h := mul_le_mul_of_nonneg_left
    (l1_grad_diff_bound hc.total _ _ hf.positive hg.positive) hR
  apply le_trans _ h
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_pos (hf.positive j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr j) (abs_nonneg _)

-- Sketch: Combine the reference gap with the perturbation budget at the
-- final scale. The resulting certificate can be checked independently.
theorem corrected_exit (hc : I.SmoothCosts L) (hf : I.StrictlyFeasible f)
    (hg : I.StrictlyFeasible g) (hR : 0 ≤ R) (hr : ∀ j, I.P I.cap j ≤ R * I.load f j)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 < δ) (hτ : 0 < τ) (hcap : 8 * I.m ≤ τ * δ)
    (hgap : I.objective f - I.lowerBound f p ≤ I.nu / τ)
    (herror : I.motion f g p q + I.gradientBudget L R f g ≤ δ / 8) :
    I.Certified ε δ g q := by
  apply certified_of_gap hg he he' hd hτ hcap
  apply (nonlinear_gap hc hf hg hR hr p q).trans
  rw [add_assoc]
  exact add_le_add hgap herror

end BlockFlow.BlockInstance
