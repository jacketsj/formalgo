import BlockFlow.Ipm.Nonlinear.Sparse.Linear
import BlockFlow.Ipm.Nonlinear.Sparse.Work
import BlockFlow.Impl.BuildDataCost

/-! # Nonlinear saddle data from the existing IPM builder -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Impl Engine Spec Saddle Cache

variable {V : Type} {N p q n m J l : ℕ}

/-- Explicit numbering of scalar blocks agrees with coordinate numbering.
Use the original block map only for grouping the resulting rows. -/
def prepareM [Inhabited V] (x : IpmIn V n m J l J)
    (e : Fin N ≃ Fin (m + (m + J))) (f : Fin p ≃ Fin (l + J))
    (block : Fin N → Fin q) : Method (OpRet V) (Input V N p q) := do
  let d ← buildDataM x
  pure (pull d.1 e f block id)

def buildM [Inhabited V] (x : IpmIn V n m J l J)
    (e : Fin N ≃ Fin (m + (m + J))) (f : Fin p ≃ Fin (l + J))
    (block : Fin N → Fin q) : Method (OpRet V) (Data V N p q) := do
  let u ← prepareM x e f block
  aggregateM u

variable {I : BlockInstance} {X : I.Coord → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {h α mu : ℝ}
    {y : I.Row → ℝ} {st : I.Stage} (hyp : Hyp I X cuts gC h α mu) (ht : 0 ≤ st.tau)
    {x : IpmIn ℝ I.n I.m I.J cuts.length I.J}

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp ht
local notation "rep" =>
  IpmIn.Rep (singles I) X y (stage st) (gC (I.loadOf X)) cuts α h mu x

-- Sketch: Undo the two permutations of the singleton system.
-- Both explicit numberings list flows, slacks, then loads.
theorem single_id (y : I.Row → ℝ) :
    (linearSystem y st hyp ht).blk = id := by
  funext c
  let e := coordNumber I
  let b := (Fintype.equivFin (singles I).Coord).symm.trans (numB (singles I))
  have he : (system (I := singles I) X y (stage st)
      (fun _ => gC (I.loadOf X)) cuts (singleHyp hyp) ht).blk = id := by
    funext i
    let g := Fintype.equivFin (singles I).Coord
    have hb (v : (singles I).Coord) : blkOf (singles I) v = v := by
      rcases v with z|z|z <;> rfl
    change g (blkOf (singles I) (g.symm i)) = i
    rw [hb, Equiv.apply_symm_apply]
  change b ((system (I := singles I) X y (stage st)
      (fun _ => gC (I.loadOf X)) cuts (singleHyp hyp) ht).blk (e.symm c)) = c
  rw [he]
  exact e.apply_symm_apply c

theorem prepare_rep_with (hx : rep) :
    (evalExact (prepareM x (coordNumberWith eC) (priceNumberWith eP) (sys).blk)).Rep sys := by
  have hh := pull_rep (hx.buildVal_rep (singleHyp hyp) ht) (linear_agreement_with y st hyp ht eC eP eB)
  have he := single_id hyp ht y
  unfold linearSystem at he
  rw [he] at hh
  simp only [prepareM, evalExact_bind, evalExact_pure]
  exact hh

-- Sketch: The gradient frozen at X is used only at displacement
-- zero. The sparse representation is for the nonlinear system itself.
theorem build_rep_with (hx : rep) :
    let d := evalExact (buildM x (coordNumberWith eC) (priceNumberWith eP) (sys).blk)
    d.Rep sys ∧ ∀ j, StrictMono fun k : Fin (d.columns j).length => ((d.columns j).get k).1 := by
  have hu := prepare_rep_with (eC := eC) (eP := eP) (eB := eB) hyp ht hx
  have hd := system_disjoint_with y st eC eP eB hyp ht
  unfold buildM
  rw [evalExact_bind]
  exact ⟨aggregate_rep hd hu, aggregate_order hd hu⟩


/-- `prepare_rep_with` in the arbitrary numbering. -/
theorem prepare_rep (hx : rep) :
    (evalExact (prepareM x (coordNumber I) (priceNumber I cuts.length)
      (system X y st gC cuts hyp ht).blk)).Rep (system X y st gC cuts hyp ht) :=
  prepare_rep_with hyp ht hx

/-- `build_rep_with` in the arbitrary numbering. -/
theorem build_rep (hx : rep) :
    let d := evalExact (buildM x (coordNumber I) (priceNumber I cuts.length)
      (system X y st gC cuts hyp ht).blk)
    d.Rep (system X y st gC cuts hyp ht) ∧ ∀ j, StrictMono fun k : Fin (d.columns j).length => ((d.columns j).get k).1 :=
  build_rep_with hyp ht hx

end BlockFlow.Ipm.Nonlinear.Sparse
