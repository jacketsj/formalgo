import BlockFlow.Ipm.Nonlinear.CostTable.Service
import BlockFlow.Ipm.Nonlinear.Oracle.LocalCost

/-! # Match an original cost-block layout to the saddle load fiber

The stored local group order specifies a valid enumeration of the
 corresponding saddle fiber. Both directions use the original
coordinate/block index maps and the prepared rank/slot tables.
In particular the local cost supplied to the saddle oracle is
exactly the same function as its full-table local counterpart. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Saddle Rbcd Rbcd.BlockSolver BlockFlow.Ipm.Nonlinear.Oracle BlockFlow.Gen.BinaryRounding

variable {I : BlockInstance} {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

noncomputable def loadBlock (B : Fin I.K) : Fin (sys).q :=
  eB (.inr (.inr B))

theorem loadBlock_at (B : Fin I.K) : blockAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B)=.inr (.inr B) := by
  unfold blockAt loadBlock
  rw [Equiv.symm_apply_apply]

theorem loadBlock_mem_with (B : Fin I.K) (j : Fin I.J) :
    (sys).blk (eC (.inr (.inr j)))=loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B ↔ I.block j=B := by
  change eB
    (blkOf I ((eC).symm (eC (.inr (.inr j)))))=
      eB (.inr (.inr B)) ↔ _
  rw [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  simp [blkOf]

/-- A member of a saddle load block is necessarily one original
load coordinate. The other constructors are eliminated using its
block certificate. -/
noncomputable def groupAt (B : Fin I.K) (c : Fiber sys (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B)) : Fin I.J :=
  match he : coordAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val with
  | .inl e => False.elim (by
      have hk := fiber_key (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ _ c
      rw [he,loadBlock_at] at hk
      cases hk)
  | .inr (.inl e) => False.elim (by
      have hk := fiber_key (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ _ c
      rw [he,loadBlock_at] at hk
      cases hk)
  | .inr (.inr j) => j

theorem groupAt_coord (B : Fin I.K) (c : Fiber sys (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B)) :
    coordAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val=.inr (.inr (groupAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c)) := by
  unfold groupAt
  split
  · rename_i e he
    have hk := fiber_key (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ _ c
    rw [he,loadBlock_at] at hk
    cases hk
  · rename_i e he
    have hk := fiber_key (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ _ c
    rw [he,loadBlock_at] at hk
    cases hk
  · assumption

theorem groupAt_block (B : Fin I.K) (c : Fiber sys (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B)) : I.block (groupAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c)=B := by
  have hk := fiber_key (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ _ c
  rw [groupAt_coord (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c,loadBlock_at] at hk
  exact Sum.inr.inj (Sum.inr.inj hk)

variable {L : Layout I.J I.K} (hl : Valid L I.block) (ranks : Vector Nat I.J) (hr : RankRep L ranks)

/-- The actual inverse of a local load-block index. -/
noncomputable def saddleSlot (B : Fin I.K) (l : Fin (width L B)) : Fiber sys (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B) :=
  ⟨eC (.inr (.inr (slot L B l))),
    (loadBlock_mem_with (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B _).mpr (hl.belongs B l)⟩

theorem groupAt_slot (B : Fin I.K) (l : Fin (width L B)) :
    groupAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B (saddleSlot (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl B l)=slot L B l := by
  have he := groupAt_coord (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B (saddleSlot (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl B l)
  unfold saddleSlot coordAt at he
  rw [Equiv.symm_apply_apply] at he
  exact (Sum.inr.inj (Sum.inr.inj he)).symm

/-- The saddle fiber's local indexing follows the stored group
order, so its cost provider can consume that exact same vector. -/
noncomputable def loadFiberIndex (B : Fin I.K) : Fiber sys (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B)≃Fin (width L B) where
  toFun c := localIndex hl ranks hr B (groupAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c) (groupAt_block (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c)
  invFun := saddleSlot (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl B
  left_inv c := by
    apply Subtype.ext
    change eC (.inr (.inr (slot L B (localIndex hl ranks hr B (groupAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c) (groupAt_block (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c)))))=c.val
    rw [slot_localIndex hl ranks hr,← groupAt_coord (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B c,coordAt,Equiv.apply_symm_apply]
  right_inv l := by
    apply Fin.ext
    change vectorFn ranks (groupAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B (saddleSlot (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl B l))=l.val
    rw [groupAt_slot (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl B l,hr]

-- Sketch: Both extensions read their local slot for members
-- of B and use the same dummy scalar outside the block.
theorem loadExtend_eq (B : Fin I.K) (u : Fin (width L B)→ℝ) :
    extendLoad (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B) (loadFiberIndex (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl ranks hr B) u=
      replace hl ranks hr B (fun _=>1) u := by
  funext j
  unfold extendLoad replace
  dsimp only
  by_cases hj : I.block j=B
  · have hc := (loadBlock_mem_with (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B j).mpr hj
    rw [dif_pos hc,dif_pos hj]
    congr 1
    apply Fin.ext
    change vectorFn ranks (groupAt (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B ⟨eC (.inr (.inr j)),hc⟩)=vectorFn ranks j
    congr 1
    have he := groupAt_coord (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B ⟨eC (.inr (.inr j)),hc⟩
    simp only [coordAt,Equiv.symm_apply_apply,Sum.inr.injEq] at he
    exact he.symm
  · rw [dif_neg (fun hm=>hj ((loadBlock_mem_with (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B j).mp hm)),dif_neg hj]

theorem saddle_localCost_eq (B : Fin I.K) :
    Oracle.localCost (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ (loadBlock (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ B) (loadFiberIndex (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl ranks hr B)=
      CostTable.localCost I hl ranks hr B := by
  funext u
  unfold Oracle.localCost CostTable.localCost
  rw [loadBlock_at,loadExtend_eq (y:=y) (eC := eC) (eP := eP) (eB := eB) hyp hτ hl ranks hr]

/-- `loadBlock_mem_with` in the arbitrary numbering. -/
theorem loadBlock_mem (B : Fin I.K) (j : Fin I.J) :
    (system X y st gC cuts hyp hτ).blk (Fintype.equivFin I.Coord (.inr (.inr j)))=
      loadBlock (y:=y) (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _) hyp hτ B ↔ I.block j=B :=
  loadBlock_mem_with (y:=y) (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _) hyp hτ B j

end BlockFlow.Ipm.Nonlinear.CostTable
