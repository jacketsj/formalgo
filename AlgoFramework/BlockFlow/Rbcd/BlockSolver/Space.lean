import BlockFlow.Rbcd.Ellipsoid.Solver.MonotoneSolve
import BlockFlow.Rbcd.General.Helpers
import BlockFlow.Rbcd.LocalSolve
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Block coordinates for ellipsoid search

Only selected coordinates vary. Two independent zero-root coordinates
keep the search dimension at least two, even for empty and scalar blocks.
The rate and residual use the original saddle system.
-/
namespace BlockFlow.Rbcd.BlockSolver

open Finset SaddleSystem
open scoped RealInnerProductSpace

variable (S : SaddleSystem) (i : Fin S.q)

abbrev Fiber := {c : Fin S.N // S.blk c = i}
abbrev Axis := Bool ⊕ Fiber S i
abbrev Space := EuclideanSpace ℝ (Axis S i)

theorem dimension : Module.finrank ℝ (Space S i) = 2 + S.blockDim i := by
  simp [Space, Axis, Fiber, blockDim, Fintype.card_subtype]

/-- Read the chosen coordinates and zero the padding. -/
noncomputable def pack (w : Fin S.N → ℝ) : Space S i :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) fun c => w c.val)

/-- Preserve a supplied vector off the selected block. -/
noncomputable def put (r : Fin S.N → ℝ) (x : Space S i) (c : Fin S.N) :=
  if h : S.blk c = i then x (.inr ⟨c,h⟩) else r c

theorem put_mem (r : Fin S.N → ℝ) (x : Space S i) (c : Fiber S i) :
    put S i r x c.val = x (.inr c) := dif_pos c.property

theorem put_off (r : Fin S.N → ℝ) (x : Space S i) (c : Fin S.N) (h : S.blk c ≠ i) :
    put S i r x c = r c := dif_neg h

def Interior (x : Space S i) : Prop := ∀ c : Fiber S i, S.lo c.val < x (.inr c)

theorem put_dom {r : Fin S.N → ℝ} (hr : S.Dom r)
    {x : Space S i} (hx : Interior S i x) : S.Dom (put S i r x) := by
  intro c
  unfold put
  split
  · rename_i h
    exact hx ⟨c,h⟩
  · exact hr c

-- Sketch: Every queried component depends only on the selected block.
theorem put_local (r r' : Fin S.N → ℝ) (x : Space S i) (c : Fiber S i) :
    S.F (put S i r x) c.val = S.F (put S i r' x) c.val := by
  apply S.F_local
  intro a ha
  simp [put, ha.trans c.property]

theorem put_pack (w : Fin S.N → ℝ) (c : Fiber S i) :
    put S i 0 (pack S i w) c.val = w c.val := by
  rw [put_mem]
  rfl

theorem abs_coord {A : Type} [Fintype A] (x : EuclideanSpace ℝ A) (a : A) :
    |x a| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x a

theorem put_diff (x y : Space S i) (c : Fin S.N) :
    |put S i 0 x c - put S i 0 y c| ≤ ‖x-y‖ := by
  by_cases h : S.blk c = i
  · simpa [put, h] using abs_coord (x-y) (.inr ⟨c,h⟩)
  · simp [put, h]

-- Sketch: Restrict the monotonicity pairing to the nonzero terms.
theorem F_mono (x y : Space S i) (hx : Interior S i x) (hy : Interior S i y) :
    0 ≤ ∑ c : Fiber S i, (S.F (put S i 0 x) c.val - S.F (put S i 0 y) c.val) *
      (x (.inr c) - y (.inr c)) := by
  have h := S.F_mono _ _ (put_dom S i S.lo_neg hx) (put_dom S i S.lo_neg hy)
  have he := Fintype.sum_subtype_add_sum_subtype (fun c => S.blk c = i)
    (fun c => (S.F (put S i 0 x) c - S.F (put S i 0 y) c) *
      (put S i 0 x c - put S i 0 y c))
  have h' := h.trans_eq he.symm
  have hp : ∀ c : {c // ¬ S.blk c = i}, S.blk c.val ≠ i := fun c => c.property
  have hq : ∀ c : Fiber S i, S.blk c.val = i := fun c => c.property
  simpa [put, hp, hq] using h'

end BlockFlow.Rbcd.BlockSolver
