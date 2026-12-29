import BlockFlow.Rbcd.BlockSolver.Space
import BlockFlow.Rbcd.BlockSolver.Regularity

/-! # The block equation in local coordinates -/
namespace BlockFlow.Rbcd.BlockSolver

open Finset SaddleSystem

variable (S : SaddleSystem) (i : Fin S.q)

theorem put_pack_zero (w : Fin S.N → ℝ) :
    put S i 0 (pack S i w) = restrict S i w := by
  ext c
  by_cases h : S.blk c = i
  · simpa [restrict, h] using put_pack S i w ⟨c,h⟩
  · simp [put, restrict, h]

variable (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)

noncomputable def rhs (c : Fin S.N) :=
  H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / S.blockRate r v i

noncomputable def residual (x : Space S i) : Space S i :=
  WithLp.toLp 2 fun a => H (x a) + Sum.elim (fun _ => 0)
    (fun c : Fiber S i => S.F (put S i 0 x) c.val / S.blockRate r v i - rhs S i r v c.val) a

-- Sketch: Block locality makes the zero extension interchangeable
-- with the full response vector on each selected component.
theorem stationary {w : Fin S.N → ℝ} (hw : S.IsBlockResponse r v i w) :
    residual S i r v (pack S i w) = 0 := by
  ext a
  cases a with
  | inl b => exact add_zero (H 0) |>.trans H_zero
  | inr c =>
    change H (w c.val) +
      (S.F (put S i 0 (pack S i w)) c.val / S.blockRate r v i - rhs S i r v c.val) = 0
    have he : S.F (put S i 0 (pack S i w)) c.val = S.F w c.val := by
      apply S.F_local
      exact fun a ha => put_pack S i w ⟨a,ha.trans c.property⟩
    rw [he, ← add_sub_assoc]
    exact sub_eq_zero.mpr (hw.2.2 c.val c.property)

-- Sketch: Reinsert only the selected coordinates. Their scalar
-- residuals are bounded by the norm of the returned vector.
theorem accepted (hr : S.Dom r) (x : Space S i) (hx : Interior S i x) {ω : ℝ}
    (ha : ‖residual S i r v x‖ ≤ ω) : S.IsApproxBlockResponse r v i ω (put S i r x) := by
  refine ⟨put_dom S i hr hx, put_off S i r x, ?_⟩
  intro c hc
  let a : Fiber S i := ⟨c,hc⟩
  have he := (abs_coord (residual S i r v x) (.inr a)).trans ha
  change |H (x (.inr a)) + (S.F (put S i 0 x) c / S.blockRate r v i - rhs S i r v c)| ≤ ω at he
  rw [← add_sub_assoc, ← put_local S i r 0 x a, ← put_mem S i r x a] at he
  exact he

-- Sketch: A selected coordinate contributes one unit before scaling.
theorem rate_ge_one (c : Fiber S i) : 1 ≤ S.blockRate r v i := by
  have hd : 1 ≤ ((univ.filter fun a => S.blk a = i).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨c.val, mem_filter.mpr ⟨mem_univ _,c.property⟩⟩
  have hv : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    sum_nonneg fun j _ => mul_nonneg (mBlock_nonneg_gen S i j) (aCoef_nonneg_gen S v j)
  unfold blockRate bCoef
  have h0 : 0 ≤ ∑ c with S.blk c = i, |r c| := by positivity
  have h1 : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| := by positivity
  linarith

end BlockFlow.Rbcd.BlockSolver
