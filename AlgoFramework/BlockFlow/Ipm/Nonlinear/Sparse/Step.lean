import BlockFlow.Ipm.Nonlinear.Sparse.Update
import BlockFlow.Ipm.Nonlinear.Cache.Tape

/-! # A sparse refinement from local gradients to the next numerical state

The input cuts, settings and decoded trial tables are supplied by the
driver. Preparation, all retries and the final update share one frame.
The stage label stays unchanged throughout a refinement.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Impl Driver Loop Spec Gen.Curvature Raw Cache Gen
open Rbcd BlockSolver BlockSolver.Arithmetic Engine.Independent

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
    {L : CostTable.Layout I.J I.K} (calls : CostTable.Calls L ℝ)
    (rows : CutRows j) (FCall : ∀ i, BlockCall (systemFor j) i ℝ)

local notation "S" => systemFor j
local notation "U" => config d a j.ok j.cuts
abbrev TrialList := List (Refine.Trial (U).b.D (U).b.K)

abbrev Numbers (I : BlockInstance) := IpmPoint ℝ I.n I.m I.J × ℝ

def numbers (t : IpmState I) : Numbers I := (Layout.point I t.X t.y, t.Γ)

noncomputable def finishM (x : IpmIn ℝ I.n I.m I.J j.cuts.length I.J)
    (z : Option (Pair S ℝ)) : Method (OpRet ℝ) (Option (Numbers I)) := do
  match z with
  | none => pure none
  | some (r,v) =>
    let u ← applyM j x r v
    let ten : ℝ ← Method.ask (R := OpRet ℝ) (.const 10)
    let g : ℝ ← Method.ask (R := OpRet ℝ) (.div (atPoint j).Γ ten)
    pure (some (u,g))

noncomputable def stepM (gs : TrialList j) : Method (OpRet ℝ) (Option (Numbers I)) := do
  let x ← sourceM j calls rows
  let data ← buildM x (coordNumberWith (Saddle.coordNum I))
    (priceNumberWith (Saddle.cutNum I j.cuts.length)) (S).blk
  let cols ← columnsM data
  let z ← (jobProgram j data cols FCall).retryM (blocks d a j) gs
  finishM j x z

theorem finish_eq (hr : Layout.Rows j.cuts rows) (w : Fin I.J → ℝ)
    (z : Option (Pair S ℝ)) :
    evalExact (finishM j (frame j rows w) z) =
      (z.map fun u => refineResultNum (atPoint j) j.cuts (parameter j) u.1 u.2).map numbers := by
  rcases z with _|⟨r,v⟩
  · exact evalExact_pure _
  · simp only [finishM, evalExact_bind, apply_eq j hr, evalExact_ask, evalOp,
      Rat.cast_ofNat, evalExact_pure]
    rfl

noncomputable def prepared :=
  let data := evalExact (dataM j calls rows)
  jobProgram j data (evalExact (columnsM data)) FCall

theorem source_frame :
    ∃ w, evalExact (sourceM j calls rows) = frame j rows w := by
  rw [sourceM, evalExact_bind, evalExact_pure]
  exact ⟨_,rfl⟩

-- Sketch: Share the same gradient and sparse columns in the retry
-- program and in the update. Failure skips the update altogether.
theorem step_eq (hr : Layout.Rows j.cuts rows) (gs : TrialList j) :
    evalExact (stepM j calls rows FCall gs) =
      (jobResult j (prepared j calls rows FCall) gs).map numbers := by
  simp only [stepM, prepared, dataM, jobResult, evalExact_bind]
  obtain ⟨w, hw⟩ := source_frame j calls rows
  rw [hw]
  exact finish_eq j rows hr w _

end BlockFlow.Ipm.Nonlinear.Sparse
