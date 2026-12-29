import BlockFlow.Ipm.Driver.PointSize
import BlockFlow.Ipm.Nonlinear.Exit.Gradient

/-! # Cost growth under a bounded change in the barrier gradient

Paper §5.2. Use only the baseline cost and progress. No upper bound on
the cost in the surrounding box is required.
-/
namespace BlockFlow.Ipm.Nonlinear.Local

open Gen.Curvature Finset Driver

variable {I : BlockInstance} {L B G : ℝ} {st : I.Stage} {X Z : I.Coord → ℝ}

noncomputable def growth (L B G : ℝ) := B + (1 + (B + 2) * (5 * L)) * G

-- Sketch: Bound the forward divergence by progress. Control the remaining
-- linear term by relative coordinate ratios and the first-derivative bound.
theorem cost_growth (hc : CurvatureBound L I.totalCost) (ht : 0 < st.tau)
    (hx : I.Pos X) (hz : I.Pos Z) (hb : 0 ≤ B)
    (hj : I.Jmeas (costGrad I.totalCost) st X Z ≤ B)
    (hg : st.tau * I.totalCost (I.loadOf X) ≤ G) :
    st.tau * I.totalCost (I.loadOf Z) ≤ growth L B G := by
  have hxp : I.loadOf X ∈ posOrthant := fun j => hx (.inr (.inr j))
  have hzp : I.loadOf Z ∈ posOrthant := fun j => hz (.inr (.inr j))
  have hd : st.tau * bregman I.totalCost (I.loadOf Z) (I.loadOf X) ≤ B := by
    rw [Progress.J_eq _ _ hx hz] at hj
    have hrev := mul_nonneg ht.le (bregman_nonneg hc _ _ hxp hzp)
    unfold Progress.bregC at hj
    unfold bregman at *
    linarith only [hj, hrev, Progress.barrierPart_nonneg hx hz]
  have hlin : ∑ j, costGrad I.totalCost (I.loadOf X) j * (I.loadOf Z j - I.loadOf X j) ≤
      (B + 2) * (5 * L * I.totalCost (I.loadOf X)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (l1_grad_bound hc _ hxp) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
    have hr : I.loadOf Z j / I.loadOf X j ≤ B + 2 :=
      (ratio_bounds_of_progress hc st ht hx hz hj (.inr (.inr j))).1
    have ha : |I.loadOf Z j - I.loadOf X j| ≤ (B + 2) * I.loadOf X j := by
      rw [div_le_iff₀ (hxp j)] at hr
      apply abs_le.mpr
      constructor <;> nlinarith [hxp j, hzp j]
    rw [abs_mul, abs_mul, abs_of_pos (hxp j), mul_comm |costGrad _ _ _|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  unfold growth
  have hl := hc.1
  have hk : 0 ≤ 1 + (B + 2) * (5 * L) := by positivity
  unfold bregman at hd
  linarith only [hd, mul_le_mul_of_nonneg_left hlin ht.le, mul_le_mul_of_nonneg_left hg hk]

end BlockFlow.Ipm.Nonlinear.Local
