import BlockFlow.Ipm.Nonlinear.Adaptive.Action

/-! # Feed the numerical output into each later adaptive choice -/
namespace BlockFlow.Ipm.Nonlinear.Adaptive

open Engine Impl Driver Loop Spec Raw Gen BinaryReplay Sparse
open Rbcd BlockSolver BlockSolver.Arithmetic

variable {I : BlockInstance} {d : Problem I} {a : ℕ}
open Tape.Installed

variable (v : Services d a) (src : CutSource d a)

noncomputable def loopM (xs : List ℕ) :
    ℕ → ℕ → State I → Method (OpRet ℝ) (Reply (State I))
  | 0, i, s => pure (some s, i)
  | n+1, i, s => do
    let z ← actionM v src xs i s
    match z.1 with
    | none => pure (none,z.2)
    | some t => loopM xs n z.2 t

-- Sketch: Run both loops from the same offset. The dispatch
-- equation gives both the next state and the new cursor, so the
-- induction applies also after any number of earlier retries.
theorem loop_eq (xs : List ℕ) (n i : ℕ) (s : State I) :
    evalExact (loopM v src xs n i s) =
      BinaryReplay.run xs (Tape.Installed.runM src n s) i := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    rw [loopM, evalExact_bind, action_eq, Tape.Installed.runM, run_bind]
    cases (BinaryReplay.run xs (Tape.Installed.stepM src s) i).1 with
    | none => rfl
    | some t => exact ih _ _

noncomputable def program (xs : List ℕ) (i : ℕ) :
    Method (OpRet ℝ) (Reply (ExitResult I)) := do
  let z ← loopM v src xs (actionLimit d.schedule) i (Work.initial d).val
  pure (Raw.check d (Raw.output z.1), z.2)

theorem program_eq (xs : List ℕ) (i : ℕ) :
    evalExact (program v src xs i) = Tape.Installed.solveTape src xs i := by
  rw [program, evalExact_bind, loop_eq, evalExact_pure,
    Tape.Installed.solveTape, Tape.Installed.solveM, run_map]
  rfl

end BlockFlow.Ipm.Nonlinear.Adaptive
