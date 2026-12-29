import BlockFlow.Ipm.Nonlinear.Oracle.BlockMap

/-! Reference interpretation of the cost-gradient oracle for
connecting the actual grouped arithmetic with the mathematical
block law. The execution API remains `CostCall` with the supplied
external cost-gradient fee. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Saddle Rbcd Rbcd.BlockSolver Engine BlockFlow.Spec

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

/-- Mathematical interpretation of one cost-gradient request.
The local vector is extended by one in unselected coordinates
only for the specification of the original gradient function. -/
noncomputable def referenceCost {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k) : CostCall ℝ k :=
  fun z=>pure fun l=>
    match coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ (index.symm l).val with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr j) => gC (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z) j

theorem referenceCost_spec {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k) :
    CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index (referenceCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) := by
  intro z hz c j hc
  unfold referenceCost
  rw [evalExact_pure,Equiv.symm_apply_apply,hc]

/-- Actual grouped arithmetic interpreted with the mathematical
cost-gradient oracle. -/
noncomputable def referenceBlockMap (i : Fin (sys).q) : Arithmetic.BlockCall sys i ℝ :=
  sourceBlockMap (eC := eC) (eP := eP) (eB := eB) hyp hτ i (referenceCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i (fiberIndex sys i))

theorem referenceBlockMap_spec (i : Fin (sys).q) : Arithmetic.FSpec sys i (referenceBlockMap (eC := eC) (eP := eP) (eB := eB) hyp hτ i) :=
  sourceBlockMap_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i _ (referenceCost_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i _)

end BlockFlow.Ipm.Nonlinear.Oracle
