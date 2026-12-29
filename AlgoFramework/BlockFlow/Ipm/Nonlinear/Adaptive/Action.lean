import BlockFlow.Ipm.Nonlinear.Adaptive.Kernel
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Solve

/-! # Adaptive actions with actual arithmetic refinements

The binary hierarchy sampler consumes the prefix of each reservation.
The numerical solver continues at the returned offset. Only funded
requests start an arithmetic solve.
-/
namespace BlockFlow.Ipm.Nonlinear.Adaptive

open Engine Impl Driver Loop Spec Raw Gen BinaryReplay Sparse
open Rbcd BlockSolver BlockSolver.Arithmetic

variable {I : BlockInstance} {d : Problem I} {a : ℕ}
open Tape.Installed

variable (v : Services d a) (src : CutSource d a)

abbrev Reply (A : Type) := Option A × ℕ

noncomputable def dispatchM (s : IpmState I) (h : Ready d s) (cs : Cuts I)
    (xs : List ℕ) (i : ℕ) : Method (OpRet ℝ) (Reply (IpmState I)) := by
  classical
  exact if hf : Tape.Funded d a h cs then do
    let j : Job d a := ⟨s,h,cs,hf.1⟩
    let z ← callM v j xs i
    pure (z.map (restore s.st), i + Tape.requestedBits d a h cs)
  else pure (none,i)

theorem dispatch_eq (s : IpmState I) (h : Ready d s) (cs : Cuts I) (xs : List ℕ) (i : ℕ) :
    evalExact (dispatchM v s h cs xs i) =
      BinaryReplay.run xs (Tape.fundedTrialM d a h cs) i := by
  unfold dispatchM
  split
  next hf =>
    simp only [evalExact_bind, evalExact_pure]
    exact invoke_eq v (⟨s,h,cs,hf.1⟩ : Job d a) hf xs i
  next hf =>
    rw [Tape.fundedTrialM, if_neg hf]
    rfl

noncomputable def solveAtM (s : IpmState I) (xs : List ℕ) (i : ℕ) :
    Method (OpRet ℝ) (Reply (IpmState I)) := by
  classical
  exact if h : Ready d s then
    let next := BinaryReplay.run xs (src.draw (point d s).X h.range) i
    dispatchM v s h next.1 xs next.2
  else pure (none,i)

theorem solveAt_eq (s : IpmState I) (xs : List ℕ) (i : ℕ) :
    evalExact (solveAtM v src s xs i) =
      BinaryReplay.run xs (Tape.Installed.refineM src s) i := by
  unfold solveAtM Tape.Installed.refineM
  split
  · rw [run_bind]
    exact dispatch_eq v s _ _ _ _
  · rfl

noncomputable def actionM (xs : List ℕ) (i : ℕ) :
    State I → Method (OpRet ℝ) (Reply (State I))
  | .finished out => pure (some (.finished out),i)
  | .active p 0 s => pure (Raw.stage d p s,i)
  | .active p (r+1) s => do
    let z ← solveAtM v src s xs i
    pure (z.1.map (.active p r),z.2)

theorem action_eq (xs : List ℕ) (i : ℕ) (s : State I) :
    evalExact (actionM v src xs i s) =
      BinaryReplay.run xs (Tape.Installed.stepM src s) i := by
  cases s with
  | finished => rfl
  | active p r s =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [actionM, evalExact_bind, solveAt_eq, evalExact_pure, Tape.Installed.stepM, run_map]

end BlockFlow.Ipm.Nonlinear.Adaptive
