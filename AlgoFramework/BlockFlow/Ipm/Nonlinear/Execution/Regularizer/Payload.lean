import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.PublicLimit
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.ExactBill
import BlockFlow.Ipm.Nonlinear.Execution.Payload
import BlockFlow.Ipm.Nonlinear.Sparse.SetupFee

/-! # Regularizer lowering of the actual solver payload

The actual sparse source and build produce represented numerical
data and compact column trees. Their ordinary field fees are
independent of the regularizer price. The subsequent all-tape retry
trace is covered by the public query fuel. This transfers through
the established computed-payload equality. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Driver Gen Loop Raw Adaptive Rbcd Cache Sparse
open BlockSolver BlockSolver.Arithmetic Impl Parameters

variable {I : BlockInstance} {d : Problem I} {a : Nat}
    (v : Services d a) (j : Job d a) (rows : CutRows j)

local notation "S" => systemFor j
local notation "f" => publicFuel d a

-- Sketch: The source data are represented for every guarded job,
-- not only successful hierarchy samples. The stored sparse tree
-- representation is the actual input to the traced retry loop.
theorem step_trace (hr : Layout.Rows j.cuts rows)
    {ph : Phase} {r : Nat} (hs : Reachable.GammaInv d.schedule (.active ph r j.state))
    (T : Nat) (hC : ∀ hCost b z, (v.calls b z).Accounts (opFee hCost)
      (fun out t => out.cost+t ≤ T))
    (hF : ∀ i x, Trace FieldQuery (v.localMap j i x))
    (gs : TrialList j) :
    Trace (Supported f) (Sparse.stepM j v.calls rows (v.localMap j) gs) := by
  let x := evalExact (sourceM j v.calls rows)
  have hx := source_rep j v.correct hr
  obtain ⟨w,hw⟩ := source_frame j v.calls rows
  have hbuild : Trace (Supported f) (buildM x (coordNumberWith (Saddle.coordNum I))
      (priceNumberWith (Saddle.cutNum I j.cuts.length)) (S).blk) := by
    apply supported_of_link f
    intro hCost
    exact build_within_with (Raw.safe d j.ok (qualityCert d a) j.cuts) j.ok.scale hx j.fits.sparse hCost
  let data := evalExact (buildM x (coordNumberWith (Saddle.coordNum I))
    (priceNumberWith (Saddle.cutNum I j.cuts.length)) (S).blk)
  have hd := build_rep_with (eC := Saddle.coordNum I) (eP := Saddle.cutNum I j.cuts.length)
    (eB := Saddle.blockNum I) (Raw.safe d j.ok (qualityCert d a) j.cuts) j.ok.scale hx
  have hcols := columnsM_spec hd.1 hd.2
  let p := jobProgram j data (evalExact (columnsM data)) (v.localMap j)
  have hp := jobProgram_rep j hd.1 hcols (v.localSpec j)
  have hl := job_limits j hs data (evalExact (columnsM data)) (v.localMap j)
  unfold Sparse.stepM
  refine (Trace.supported_of_within f (fun hCost =>
    source_within j v.calls rows hCost T v.valid (hC hCost))).bind ?_
  refine hbuild.bind ?_
  refine (Trace.supported_of_within f (columnsM_within data)).bind ?_
  change Trace (Supported f) (p.retryM (blocks d a j) gs >>= _)
  refine (retry_trace hp hl (fun i x => Trace.supported_of_field f (hF i x)) gs _).bind ?_
  change Trace (Supported f) (finishM j x _)
  rw [show x = frame j rows w from hw]
  exact Trace.supported_of_within f (fun hCost => finish_within j rows hCost hr w _)

/-- All regularizer arguments on the actual funded payload are
covered by one public logarithmic fuel. -/
theorem payload_trace (hr : Layout.Rows j.cuts rows)
    {ph : Phase} {r : Nat} (hs : Reachable.GammaInv d.schedule (.active ph r j.state))
    (T : Nat) (hC : ∀ hCost b z, (v.calls b z).Accounts (opFee hCost)
      (fun out t => out.cost+t ≤ T))
    (hF : ∀ i x, Trace FieldQuery (v.localMap j i x)) (xs : List Nat) (i : Nat) :
    Trace (Supported f) (Execution.payloadM v j rows
      (Parameters.Dispatch.sourceOutput d a j.state j.cuts).1
      (config d a j.ok j.cuts) (Execution.settings j) xs i) := by
  rw [Execution.payload_eq]
  exact (step_trace v j rows hr hs T hC hF (tables j xs i)).bind (Trace.pure _)

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
