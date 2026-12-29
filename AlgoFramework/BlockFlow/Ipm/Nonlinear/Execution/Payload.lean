import BlockFlow.Ipm.Nonlinear.Execution.Controls
import BlockFlow.Ipm.Nonlinear.Adaptive.Price

/-! # Feed the computed fields and decoded trial tables into the numerical loop -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Parameters Rbcd BlockSolver Cache Sparse
variable (v : Services d a) (j : Job d a)
local notation "sys" => saddle d a j.ok j.cuts
local notation "cfg" => config d a j.ok j.cuts
local notation "out" => Parameters.Dispatch.sourceOutput d a j.state j.cuts

variable (rows : CutRows j)

theorem block_limit (n k : ℕ) : 8 * n / k = Cap.limit n (2 / (k:ℝ)) := by
  unfold Cap.limit
  rw [show (4:ℝ) * n * (2 / (k:ℝ)) = ((↑(8 * n : ℕ) : ℝ) / k) by push_cast; ring,
    Nat.floor_div_eq_div]

noncomputable def payloadM (p : RefineOutput ℝ) (u : Raw.Settings) (w : Controls ℝ (sys).q)
    (xs : List ℕ) (i : ℕ) : Method (OpRet ℝ) (Reply (IpmState I)) := do
  let start := atPoint j
  let value ← CostTable.fullM v.layout v.calls (I.loadOf start.X)
  let x := Impl.Layout.frame (I := singles I) Function.bijective_id start.X j.state.y
    (Sparse.stage j.state.st) value.2 rows p.alpha p.h p.mu
  let data ← buildM x (coordNumberWith (Saddle.coordNum I))
    (priceNumberWith (Saddle.cutNum I j.cuts.length)) (sys).blk
  let cols ← columnsM data
  let program : Program sys ℝ :=
    { jobProgram j data cols (v.localMap j) with
      rate := w.rate, cutoff := w.cutoff, radius := w.scales.radius,
      tolerance := w.scales.error, eta := p.eta, bits := w.bits }
  let b := u.b
  let t := 2 * chosenRetries d.R a
  let gs := Tape.trialsAt xs i b.bits b.K t
  let z ← program.retryM (8 * b.K / width I) gs
  let r ← finishM j x z
  pure (r.map (restore j.state.st), i + Tape.retryBits b.bits b.K t)

-- Sketch: The supplied numerical fields coincide with those of the
-- guarded job. Reassociate the frame and loop binds without changing
-- any scalar request, and return the reserved final tape position.
theorem payload_eq (xs : List ℕ) (i : ℕ) :
    payloadM v j rows (out).1 cfg (settings j) xs i = (do
      let r ← Sparse.stepM j v.calls rows (v.localMap j) (tables j xs i)
      pure (r.map (restore j.state.st), i + Tape.requestedBits d a j.ok j.cuts)) := by
  simp only [payloadM, block_limit, Sparse.stepM, sourceM, bind_assoc, pure_bind]
  simp only [Sparse.frame, parameter, jobProgram, settings, tables, blocks, steps, Tape.requestedBits,
    Parameters.Dispatch.sourceOutput, Parameters.sourceRefine, Parameters.rawInput,
    Raw.params, systemFor]
  <;> rfl

end BlockFlow.Ipm.Nonlinear.Execution
