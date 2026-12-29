import BlockFlow.Rbcd.BlockSolver.Residual
import BlockFlow.Gen.BregGrid.Regularizer

/-! # Transfer of local regularity to the Euclidean residual -/
namespace BlockFlow.Rbcd.BlockSolver

open Finset SaddleSystem Metric
open scoped RealInnerProductSpace

-- Sketch: Expand the squared norm and bound one factor of each term.
theorem norm_sum {A : Type} [Fintype A] (x : EuclideanSpace ℝ A) :
    ‖x‖ ≤ ∑ a, |x a| := by
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_left _ h
  rw [← sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_right (by rw [← EuclideanSpace.norm_eq]; exact abs_coord x a)
    (abs_nonneg _)

variable (S : SaddleSystem) (i : Fin S.q) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
  {w : Fin S.N → ℝ} {ρ L : ℝ}

theorem pack_norm (w : Fin S.N → ℝ) :
    ‖pack S i w‖ ≤ ∑ c with S.blk c = i, |w c| := by
  refine (norm_sum _).trans ?_
  rw [Fintype.sum_sum_type, sum_subtype (F := inferInstanceAs (Fintype (Fiber S i)))
    (p := fun c => S.blk c = i) _
    (by simp) (fun c => |w c|)]
  simp [pack, Fiber]

-- Sketch: Euclidean proximity implies coordinate proximity even
-- for the zero-extended vector supplied to F.
theorem interior_ball (h : Regular S i w ρ L) (x : Space S i)
    (hx : x ∈ closedBall (pack S i w) ρ) : Interior S i x := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have hd := h.interior (put S i 0 x) (fun c => by
    rw [← put_pack_zero]
    exact (put_diff S i x _ c).trans hx)
  intro c
  simpa only [put_mem] using hd c.val

noncomputable def slope (L : ℝ) := (Fintype.card (Axis S i) : ℝ) * (1 + L)

-- Sketch: H has unit Lipschitz constant. The price term is constant
-- and the rate on an occupied block is at least one.
theorem local_lip (h : Regular S i w ρ L) (x : Space S i)
    (hx : x ∈ closedBall (pack S i w) ρ) :
    ‖residual S i r v x - residual S i r v (pack S i w)‖ ≤
      slope S i L * ‖x - pack S i w‖ := by
  have hd := put_dom S i S.lo_neg (interior_ball S i h x hx)
  rw [mem_closedBall, dist_eq_norm] at hx
  have hl := h.lip
  rw [← put_pack_zero] at hl
  have hf := hl (put S i 0 x) hd (fun c => (put_diff S i x _ c).trans hx)
    _ (put_diff S i x _)
  let y := pack S i w
  have hL := h.lip_nonneg
  apply (norm_sum _).trans
  unfold slope
  rw [mul_assoc, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  have hh : |H (x a) - H (y a)| ≤ ‖x-y‖ :=
    (Gen.BregGrid.H_lipschitz _ _).trans (abs_coord (x-y) a)
  rw [add_mul, one_mul]
  cases a with
  | inl b =>
    simpa [residual, y] using hh.trans (le_add_of_nonneg_right
      (show 0 ≤ L * ‖x-y‖ by positivity))
  | inr c =>
    have hb := rate_ge_one S i r v c
    have hr := zero_lt_one.trans_le hb
    have hdiv := div_le_self (abs_nonneg _) hb |>.trans (hf c.val)
    simp only [PiLp.sub_apply, residual, Sum.elim_inr]
    rw [add_sub_add_comm, sub_sub_sub_cancel_right, ← sub_div]
    refine (abs_add_le _ _).trans (add_le_add hh ?_)
    rw [abs_div, abs_of_pos hr]
    exact hdiv

end BlockFlow.Rbcd.BlockSolver
