import BlockFlow.Ipm.SaddleSupport
import BlockFlow.Ipm.Nonlinear.Cache.Data

/-! # Columns touched inside a load block

A block with several coordinates contains only loads. Each load
row of the saddle matrix touches just its own load price. Thus
concatenating the nonzero rows of a block creates no duplicate keys.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Rbcd Saddle PriceRep

def DisjointRows (S : SaddleSystem) : Prop :=
  ∀ c c' j, S.blk c = S.blk c' → S.M c j ≠ 0 → S.M c' j ≠ 0 → c = c'

variable {I : BlockInstance} {X : I.Coord → ℝ}
    {cuts : List (Finset (Fin (I.n + I.m)))} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {h α mu : ℝ}

theorem disjoint_raw {u v : I.Coord} (j : Fin cuts.length ⊕ Fin I.J)
    (hb : blkOf I u = blkOf I v)
    (hu : X u * I.AT (colQ I X cuts j) u ≠ 0)
    (hv : X v * I.AT (colQ I X cuts j) v ≠ 0) : u = v := by
  rcases u with e|e|a <;> rcases v with f|f|b <;>
    simp only [blkOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hb ⊢
  · exact hb
  · exact hb
  cases j with
  | inl k => simp [colQ, priceOf, BlockInstance.AT] at hu
  | inr t =>
    by_cases ha : a = t
    · by_cases hb' : b = t
      · exact ha.trans hb'.symm
      · simp [colQ, loadPrice, BlockInstance.AT, hb'] at hv
    · simp [colQ, loadPrice, BlockInstance.AT, ha] at hu

theorem system_disjoint_with (y : I.Row → ℝ) (st : I.Stage)
    (eC : CoordNum I) (eP : CutNum I cuts.length) (eB : BlockNum I)
    (hyp : Hyp I X cuts gC h α mu) (ht : 0 ≤ st.tau) :
    DisjointRows (systemWith X y st gC cuts eC eP eB hyp ht) := by
  intro c c' j hb hc hc'
  apply eC.symm.injective
  exact disjoint_raw (X := X) (cuts := cuts) (eP.symm j) (eB.injective hb) hc hc'

/-- `system_disjoint_with` in the arbitrary numbering. -/
theorem system_disjoint (y : I.Row → ℝ) (st : I.Stage)
    (hyp : Hyp I X cuts gC h α mu) (ht : 0 ≤ st.tau) :
    DisjointRows (system X y st gC cuts hyp ht) :=
  system_disjoint_with y st (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _) hyp ht

-- Sketch: At a nonzero entry only one coordinate of this block
-- contributes to the aggregate magnitude.
theorem magnitude {S : SaddleSystem} (hd : DisjointRows S)
    {c i j} (hi : S.blk c = i) (hn : S.M c j ≠ 0) :
    S.mBlock i j = |S.M c j| := by
  unfold SaddleSystem.mBlock
  rw [Finset.sum_eq_single c]
  · intro a ha hne
    have hb := (Finset.mem_filter.mp ha).2
    have hz : S.M a j = 0 := by
      by_contra h
      exact hne (hd a c j (hb.trans hi.symm) h hn)
    simp [hz]
  · simp [hi]

end BlockFlow.Ipm.Nonlinear.Sparse
