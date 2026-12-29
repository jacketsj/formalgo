import BlockFlow.Rbcd.BlockSolver.Residual

/-! # Strong monotonicity of each restricted equation inside the search ball -/
namespace BlockFlow.Rbcd.BlockSolver

open Finset SaddleSystem
open scoped RealInnerProductSpace

-- Sketch: Add the Bregman inequalities in both orders and use
-- the larger search radius to weaken each denominator.
private theorem strong_H {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    (1 / (1+R)) * (x-y)^2 ≤ (H x - H y) * (x-y) := by
  have h (a b : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
      (a-b)^2 / (2 * (1+R)) ≤ D1 a b := by
    refine le_trans ?_ (D1_lower a b)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by gcongr; exact max_le ha hb)
  have he : (1 / (1+R)) * (x-y)^2 =
      (x-y)^2 / (2 * (1+R)) + (y-x)^2 / (2 * (1+R)) := by
    have hp : 0 < 1 + R := by linarith [abs_nonneg x]
    field_simp
    ring
  rw [he]
  exact (add_le_add (h x y hx hy) (h y x hy hx)).trans (by unfold D1; apply le_of_eq; ring)

variable (S : SaddleSystem) (i : Fin S.q) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)

-- Sketch: Split the pairing into H on all axes and F on the fiber.
-- The constant right-hand sides cancel.
theorem pairing (x y : Space S i) :
    ⟪residual S i r v x - residual S i r v y, x-y⟫ =
      (∑ a, (H (x a) - H (y a)) * (x a - y a)) +
      (∑ c : Fiber S i, (S.F (put S i 0 x) c.val - S.F (put S i 0 y) c.val) *
        (x (.inr c) - y (.inr c))) / S.blockRate r v i := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_div, add_assoc]
  congr 1
  · refine sum_congr rfl fun b _ => ?_
    simp [residual, mul_comm]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [PiLp.sub_apply, Real.inner_apply, residual,
      Sum.elim_inr]
    ring

-- Sketch: The scaled F pairing is nonnegative. H supplies the modulus.
theorem strong {R : ℝ} (x y : Space S i) (hx : Interior S i x) (hy : Interior S i y)
    (hX : ‖x‖ ≤ R) (hY : ‖y‖ ≤ R) :
    (1 / (1+R)) * ‖x-y‖^2 ≤ ⟪residual S i r v x - residual S i r v y, x-y⟫ := by
  rw [pairing]
  refine le_add_of_le_of_nonneg ?_ (div_nonneg (F_mono S i x y hx hy)
    (blockRate_nonneg_gen S r v i))
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact strong_H ((abs_coord x a).trans hX) ((abs_coord y a).trans hY)

end BlockFlow.Rbcd.BlockSolver
