import BlockFlow.Ipm.Nonlinear.Sparse.TrialFee
import BlockFlow.Ipm.Nonlinear.CostTable.Work

/-! # Price the gradient table, sparse build and numerical update -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Impl Driver Loop Spec Gen.Curvature Raw Cache Gen
open Rbcd BlockSolver BlockSolver.Arithmetic Engine.Independent

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
    {L : CostTable.Layout I.J I.K} (calls : CostTable.Calls L ℝ)
    (rows : CutRows j) (FCall : ∀ i, BlockCall (systemFor j) i ℝ)

local notation "S" => systemFor j
local notation "U" => config d a j.ok j.cuts
local notation "B" => (2*cutOverlap d.R+1)

variable (hCost T : ℕ)

theorem source_within (hl : CostTable.Valid L I.block)
    (hc : ∀ b z, (calls b z).Accounts (opFee hCost) (fun r t => r.cost+t ≤ T)) :
    (sourceM j calls rows).Within (opFee hCost) (CostTable.fullFee I.J I.K T) :=
  (CostTable.fullM_within hl calls _ hCost T hc).bind (m := 0) fun _ => Method.within_pure _ _

noncomputable def finishFee := frameCost (singles I) (cutOverlap d.R) + 2

-- Sketch: Failure returns immediately. Success needs a sparse update,
-- a constant and a division to reduce the budget for the next stage.
theorem finish_within (hr : Layout.Rows j.cuts rows) (w : Fin I.J → ℝ)
    (z : Option (Pair S ℝ)) :
    (finishM j (frame j rows w) z).Within (opFee hCost) (finishFee (d := d)) := by
  rcases z with _|⟨r,v⟩
  · exact (Method.within_pure _ _).mono (Nat.zero_le _)
  · refine (apply_within j hr w r v hCost).bind ?_
    intro u
    refine (Method.within_ask (R:=OpRet ℝ) (.const 10) (opFee hCost)).bind (m := 1) ?_
    intro ten
    exact (Method.within_ask (R:=OpRet ℝ) (.div (atPoint j).Γ ten) (opFee hCost)).bind
      (m := 0) fun _ => Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Sparse
