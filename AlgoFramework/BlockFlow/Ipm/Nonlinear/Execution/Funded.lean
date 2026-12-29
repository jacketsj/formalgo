import BlockFlow.Ipm.Nonlinear.Execution.Payload
import BlockFlow.Ipm.Nonlinear.Adaptive.Total

/-! # Scalar execution of a funded solve with represented cut rows -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Parameters Rbcd BlockSolver Cache Sparse
variable (v : Services d a) (j : Job d a)
local notation "sys" => saddle d a j.ok j.cuts
local notation "cfg" => config d a j.ok j.cuts
local notation "out" => Parameters.Dispatch.sourceOutput d a j.state j.cuts

variable (rows : CutRows j) (hr : Impl.Layout.Rows j.cuts rows)

include hr in
theorem payload_eval (hf : Tape.Funded d a j.ok j.cuts) (xs : List ℕ) (i : ℕ) :
    evalExact (payloadM v j rows (out).1 cfg (settings j) xs i) =
      BinaryReplay.run xs (Tape.fundedTrialM d a j.ok j.cuts) i := by
  have H := data_rep j v.correct hr
  have he := Cache.jobTapeResult_funded j H.1 (Cache.columnsM_spec H.1 H.2)
    (v.localSpec j) hf xs i
  rw [← he]
  rw [payload_eq, evalExact_bind, evalExact_pure]
  rw [step_eq j v.calls rows (v.localMap j) hr]
  let p := prepared j v.calls rows (v.localMap j)
  change (((Cache.jobResult j p (tables j xs i)).map numbers).map (restore j.state.st), _) =
    (Cache.jobResult j p (tables j xs i), _)
  unfold Cache.jobResult
  cases evalExact (p.retryM (blocks d a j) (tables j xs i)) with
  | none => rfl
  | some z =>
    exact Prod.ext (congrArg some (restore_eq
      (refineResultNum (atPoint j) j.cuts (parameter j) z.1 z.2))) rfl

noncomputable def funded (u : Parameters.Dispatch.Output ℝ) (xs : List ℕ) (i : ℕ) :
    Code (Reply (IpmState I)) := do
  let w ← (controlsM u.2 (cutOverlap d.R) (width I) (Work.bitBudget d a) (axes j)).link exact
  (payloadM v j rows u.1 u.2.raw w xs i).link exact

include hr

theorem funded_eval (hf : Tape.Funded d a j.ok j.cuts) (xs : List ℕ) (i : ℕ) :
    observe (funded v j rows out xs i) =
      BinaryReplay.run xs (Tape.fundedTrialM d a j.ok j.cuts) i := by
  have he := Parameters.Dispatch.sourceOutput_settings d a j.ok j.cuts
  rw [funded, observe_bind, observe_link, observe_link, controls_eval j _ he, he]
  exact payload_eval v j rows hr hf xs i

noncomputable def fundedFee (d : Problem I) (a T : ℕ) :=
  controlsFee (I.m + (I.m + I.K)) (Work.bitBudget d a) + slotBudget d a T

-- Sketch: Link the computed control record before invoking the
-- all-tape sparse price bound, including the entire retry budget.
theorem funded_within {hCost T : ℕ} (hp : Prices v hCost T) (xs : List ℕ) (i : ℕ) :
    (funded v j rows out xs i).Within (opFee hCost) (fundedFee d a T) := by
  have he := Parameters.Dispatch.sourceOutput_settings d a j.ok j.cuts
  unfold funded fundedFee
  have hq : I.m + (I.m + I.K) = (sys).q :=
    Parameters.Dispatch.publicShape_blocks d a j.ok j.cuts
  rw [hq]
  refine (link_exact_within (controls_within _ _ _ _ _ _)).bind_ensures (link_exact_eval _) ?_
  intro w hw
  rw [hw, controls_eval j _ he, he, payload_eq, Method.link_bind]
  have hs := step_within j v.correct hr hCost T hp.fits hp.gradient (hp.localMap j) (tables j xs i)
  refine (hs.mono ?_).bind (m := 0) fun _ => Method.within_pure _ _
  simp only [tables, Tape.trialsAt, List.length_ofFn]
  exact Nat.le_floor (Bounds.stepFee_le j hCost T _ hp.fits le_rfl)

end BlockFlow.Ipm.Nonlinear.Execution
