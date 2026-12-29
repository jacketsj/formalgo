import BlockFlow.Ipm.Nonlinear.Sparse.Replay
import BlockFlow.Ipm.Nonlinear.Sparse.StepFee

/-! # Execute a sparse refinement at a specified tape offset

The controller carries the fixed stage between refinements. All
changing numerical fields come back from the arithmetic method.
-/
namespace BlockFlow.Ipm.Nonlinear.Adaptive

open Engine Impl Driver Loop Spec Raw Gen BinaryReplay Sparse
open Rbcd BlockSolver BlockSolver.Arithmetic

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

/-- Input services for one entire solve, with a common layout and
one family of local value and gradient callbacks. -/
structure Services (d : Problem I) (a : ℕ) where
  layout : CostTable.Layout I.J I.K
  valid : CostTable.Valid layout I.block
  ranks : Vector ℕ I.J
  ranked : CostTable.RankRep layout ranks
  calls : CostTable.Calls layout ℝ
  correct : CostTable.LocalSpec I valid ranks ranked calls
  rows : (j : Job d a) → CutRows j
  covers : ∀ j, Layout.Rows j.cuts (rows j)
  localMap : (j : Job d a) → ∀ i, BlockCall (saddle d a j.ok j.cuts) i ℝ
  localSpec : ∀ j i, FSpec (saddle d a j.ok j.cuts) i (localMap j i)

def restore (st : I.Stage) (z : Numbers I) : IpmState I :=
  let (x,s,t,b,p,w) := z.1
  ⟨Sum.elim x (Sum.elim s t), Sum.elim b (Sum.elim p w), st, z.2⟩

theorem restore_eq (x : IpmState I) : restore x.st (numbers x) = x := by
  cases x
  unfold restore numbers Layout.point
  dsimp only
  congr 1 <;> funext i <;> rcases i with _|_|_ <;> rfl

variable (v : Services d a) (j : Job d a)

noncomputable def tables (xs : List ℕ) (i : ℕ) : TrialList j :=
  let b := (config d a j.ok j.cuts).b
  Tape.trialsAt xs i b.bits b.K (2*chosenRetries d.R a)

noncomputable def callM (xs : List ℕ) (i : ℕ) :=
  stepM j v.calls (v.rows j) (v.localMap j) (tables j xs i)

noncomputable def invoke (xs : List ℕ) (i : ℕ) : Option (IpmState I) × ℕ :=
  ((evalExact (callM v j xs i)).map (restore j.state.st), i + Tape.requestedBits d a j.ok j.cuts)

-- Sketch: A successful update preserves the stage and rewrites
-- the point, prices and budget. On exhaustion both results are empty.
theorem invoke_eq (hf : Tape.Funded d a j.ok j.cuts) (xs : List ℕ) (i : ℕ) :
    invoke v j xs i = run xs (Tape.fundedTrialM d a j.ok j.cuts) i := by
  have H := data_rep j v.correct (v.covers j)
  have he := Cache.jobTapeResult_funded j H.1 (Cache.columnsM_spec H.1 H.2)
    (v.localSpec j) hf xs i
  rw [← he]
  unfold invoke callM
  rw [step_eq j v.calls (v.rows j) (v.localMap j) (v.covers j)]
  let p := prepared j v.calls (v.rows j) (v.localMap j)
  change (((Cache.jobResult j p (tables j xs i)).map numbers).map (restore j.state.st), _) =
    (Cache.jobResult j p (tables j xs i), _)
  unfold Cache.jobResult
  cases evalExact (p.retryM (blocks d a j) (tables j xs i)) with
  | none => rfl
  | some z =>
    exact Prod.ext (congrArg some (restore_eq
      (refineResultNum (atPoint j) j.cuts (parameter j) z.1 z.2))) rfl

end BlockFlow.Ipm.Nonlinear.Adaptive
