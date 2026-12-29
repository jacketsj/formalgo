import BlockFlow.Ipm.Nonlinear.Oracle.Arithmetic
import BlockFlow.Ipm.Saddle

/-! # Grouped source layout for the saddle oracle

The local index is an equivalence supplied by the grouped input
layout. The source record identifies exactly the selected columns
of the saddle data; it does not prescribe a global scan at query
time. Prices, group multiplicities and base coordinates are read
from their prepared arrays. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Saddle Rbcd Rbcd.BlockSolver

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

noncomputable def coordAt (c : Fin (sys).N) : I.Coord := (eC).symm c

noncomputable def blockAt (i : Fin (sys).q) : Fin I.m⊕Fin I.m⊕Fin I.K :=
  (eB).symm i

-- Sketch: The system's block index is the finite encoding of
-- blkOf. Inverting the public block index recovers that key.
theorem fiber_key (i : Fin (sys).q) (c : Fiber sys i) :
    blkOf I (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val)=blockAt (eC := eC) (eP := eP) (eB := eB) hyp hτ i := by
  have hc := c.property
  change eB (blkOf I (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val))=i at hc
  exact (Equiv.apply_eq_iff_eq (eB)).mp (hc.trans (Equiv.apply_symm_apply _ _).symm)

/-- The cost callback is invoked only for a load block. -/
def isLoadKey (I : BlockInstance) : Fin I.m⊕Fin I.m⊕Fin I.K→Bool
  | .inr (.inr _) => true
  | _ => false

def isLoadCoord (I : BlockInstance) : I.Coord→Bool
  | .inr (.inr _) => true
  | _ => false

theorem load_key (i : Fin (sys).q) (c : Fiber sys i) :
    isLoadCoord I (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val)=isLoadKey I (blockAt (eC := eC) (eP := eP) (eB := eB) hyp hτ i) := by
  rw [← fiber_key (eC := eC) (eP := eP) (eB := eB) hyp hτ i c]
  rcases coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val with e|e|j <;> rfl

/-- The mathematical source of the prepared local arrays. The
execution accepts these arrays directly as `Data`. -/
noncomputable def sourceData {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k) : Data ℝ k where
  base := fun j=>X (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ (index.symm j).val)
  linear := fun j=>st.c (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ (index.symm j).val)
  price := fun j=>I.AT y (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ (index.symm j).val)
  mult := fun j=>I.mult (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ (index.symm j).val)
  h := h
  alpha := α
  tau := st.tau
  loads := isLoadKey I (blockAt (eC := eC) (eP := eP) (eB := eB) hyp hτ i)

-- Sketch: Layout reindexing preserves each selected reference
-- coordinate, so the source arrays retain positive base entries.
theorem source_base_pos {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k) :
    ∀ j,0 < (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index).base j := fun j=>hyp.pos _

/-- The local load vector is extended by one off this cost block
only in the mathematical oracle contract. Actual calls receive
just the k selected coordinates. -/
noncomputable def extendLoad {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (z : Vec ℝ k) (j : Fin I.J) : ℝ :=
  let c := eC (.inr (.inr j))
  if hc : (sys).blk c=i then z (index ⟨c,hc⟩) else 1

theorem extendLoad_pos {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    {z : Vec ℝ k} (hz : ∀ j,0 < z j) : ∀ j,0 < extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z j := by
  intro j
  unfold extendLoad
  dsimp only
  split
  · exact hz _
  · norm_num

-- Sketch: Every load coordinate in the same original cost block
-- has the selected system block index, by the definition of blkOf.
theorem same_load_fiber_with (i : Fin (sys).q) (c : Fiber sys i) {j j' : Fin I.J}
    (hc : coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val=.inr (.inr j)) (he : I.block j'=I.block j) :
    (sys).blk (eC (.inr (.inr j')))=i := by
  have hk := fiber_key (eC := eC) (eP := eP) (eB := eB) hyp hτ i c
  rw [hc] at hk
  change eB (blkOf I ((eC).symm
    (eC (.inr (.inr j')))))=i
  rw [Equiv.symm_apply_apply]
  change eB (.inr (.inr (I.block j')) : Fin I.m⊕Fin I.m⊕Fin I.K)=i
  rw [he]
  change eB (blkOf I (.inr (.inr j)))=i
  rw [hk]
  exact Equiv.apply_symm_apply _ _

/-- `same_load_fiber_with` in the arbitrary numbering. -/
theorem same_load_fiber (i : Fin (system X y st gC cuts hyp hτ).q)
    (c : Fiber (system X y st gC cuts hyp hτ) i) {j j' : Fin I.J}
    (hc : coordAt (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _) hyp hτ c.val=.inr (.inr j)) (he : I.block j'=I.block j) :
    (system X y st gC cuts hyp hτ).blk (Fintype.equivFin I.Coord (.inr (.inr j')))=i :=
  same_load_fiber_with (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _) hyp hτ i c hc he

end BlockFlow.Ipm.Nonlinear.Oracle
