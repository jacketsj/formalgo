import BlockFlow.Ipm.Nonlinear.Sparse.Step

/-! # Refinement law and pointwise equality on the decoded tape -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Impl Driver Loop Spec Gen.Curvature Raw Cache Gen
open Rbcd BlockSolver BlockSolver.Arithmetic Engine.Independent

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
    {L : CostTable.Layout I.J I.K} (calls : CostTable.Calls L ℝ)
    (rows : CutRows j) (FCall : ∀ i, BlockCall (saddle d a j.ok j.cuts) i ℝ)

local notation "U" => config d a j.ok j.cuts

variable {calls rows FCall} {hl : CostTable.Valid L I.block} {ranks : Vector ℕ I.J}
    {hh : CostTable.RankRep L ranks} (hc : CostTable.LocalSpec I hl ranks hh calls)
    (hr : Layout.Rows j.cuts rows) (hF : ∀ i, FSpec (saddle d a j.ok j.cuts) i (FCall i))

include hc hr hF

-- Sketch: The preparation invariant supplies ordered sparse columns.
-- The cached solver then has the trial law before the final array update.
theorem step_law (t : ℕ) :
    (tapePMF (Law.uniform (Refine.Trial (U).b.D (U).b.K)) (2*t)).map
      (fun gs => evalExact (stepM j calls rows FCall gs)) =
      (Raw.trial d j.ok (qualityCert d a) j.cuts (cutOverlap d.R) (width I) t).map
        (Option.map numbers) := by
  have H := data_rep j hc hr
  simp_rw [step_eq j calls rows FCall hr]
  change (tapePMF (Law.uniform (Refine.Trial (U).b.D (U).b.K)) (2*t)).map
    (Option.map numbers ∘ jobResult j (prepared j calls rows FCall)) = _
  rw [← PMF.map_comp]
  unfold prepared
  exact congrArg (PMF.map (Option.map numbers)) (jobResult_law j H.1 (columnsM_spec H.1 H.2) hF t)

open BinaryReplay

-- Sketch: The table decoder is deterministic at every starting position.
-- The cursor advances by the same reservation on success and failure.
theorem step_funded (hf : Tape.Funded d a j.ok j.cuts) (xs : List ℕ) (i : ℕ) :
    let tables := Tape.trialsAt xs i (U).b.bits (U).b.K (2*chosenRetries d.R a)
    let out := run xs (Tape.fundedTrialM d a j.ok j.cuts) i
    (evalExact (stepM j calls rows FCall tables), i+Tape.requestedBits d a j.ok j.cuts) =
      (out.1.map numbers, out.2) := by
  have H := data_rep j hc hr
  dsimp only
  rw [step_eq j calls rows FCall hr]
  unfold prepared
  exact congrArg (fun r : Option (IpmState I) × ℕ => (Option.map numbers r.1, r.2))
    (jobTapeResult_funded j H.1 (columnsM_spec H.1 H.2) hF hf xs i)

end BlockFlow.Ipm.Nonlinear.Sparse
