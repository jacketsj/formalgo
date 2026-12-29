import BlockFlow.Ipm.Nonlinear.Adaptive.Loop

/-! # Cost of the actual arithmetic refinements on an adaptive path

The fixed charge per driver slot pays for one refinement, including
all of its retries. The hierarchy, guards, initial state, stage changes
and final checks are outside the refinement method.
-/
namespace BlockFlow.Ipm.Nonlinear.Adaptive

open Engine Impl Driver Loop Spec Raw Gen BinaryReplay Sparse
open Rbcd BlockSolver BlockSolver.Arithmetic

variable {I : BlockInstance} {d : Problem I} {a : ℕ}
open Tape.Installed

variable (v : Services d a) (src : CutSource d a)

structure Prices (hCost T : ℕ) : Prop where
  fits : hCost ≤ Work.bitBudget d a
  gradient : ∀ b z, (v.calls b z).Accounts (opFee hCost) (fun r t => r.cost + t ≤ T)
  localMap : ∀ j i x, (v.localMap j i x).Within (opFee hCost)
    (Oracle.blockFee ((saddle d a j.ok j.cuts).blockDim i) T)

variable {hCost T b : ℕ} (hp : Prices v hCost T)
  (hb : ∀ j : Job d a, stepFee j hCost T (2*chosenRetries d.R a) ≤ b)

include hp hb

theorem call_within (j : Job d a) (xs : List ℕ) (i : ℕ) :
    ((callM v j xs i).link exact).Within (opFee hCost) b := by
  refine (step_within j v.correct (v.covers j) hCost T hp.fits hp.gradient
    (hp.localMap j) (tables j xs i)).mono ?_
  simp only [tables, Tape.trialsAt, List.length_ofFn]
  exact hb j

theorem solveAt_within (s : IpmState I) (xs : List ℕ) (i : ℕ) :
    ((solveAtM v src s xs i).link exact).Within (opFee hCost) b := by
  unfold solveAtM
  split
  · unfold dispatchM
    dsimp only
    split
    · rw [Method.link_bind]
      exact (call_within v hp hb _ xs _).bind (m := 0) fun _ => Method.within_pure _ _
    · exact (Method.within_pure _ _).mono (Nat.zero_le _)
  · exact (Method.within_pure _ _).mono (Nat.zero_le _)

theorem action_within (xs : List ℕ) (i : ℕ) (s : State I) :
    ((actionM v src xs i s).link exact).Within (opFee hCost) b := by
  cases s with
  | finished => exact (Method.within_pure _ _).mono (Nat.zero_le _)
  | active p r s =>
    cases r with
    | zero => exact (Method.within_pure _ _).mono (Nat.zero_le _)
    | succ r =>
      rw [actionM, Method.link_bind]
      exact (solveAt_within v src hp hb s xs i).bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Every action is charged at most once. Even the early
-- termination branch fits the remaining budget of the entire suffix.
theorem loop_within (xs : List ℕ) (n i : ℕ) (s : State I) :
    ((loopM v src xs n i s).link exact).Within (opFee hCost) (n*b) := by
  induction n generalizing s i with
  | zero => rw [zero_mul]; exact Method.within_pure _ _
  | succ n ih =>
    rw [loopM, Method.link_bind, Nat.succ_mul, Nat.add_comm]
    refine (action_within v src hp hb xs i s).bind ?_
    rintro ⟨_|t,k⟩
    · exact (Method.within_pure _ _).mono (Nat.zero_le _)
    · exact ih k t

theorem program_within (xs : List ℕ) (i : ℕ) :
    ((program v src xs i).link exact).Within (opFee hCost) (actionLimit d.schedule * b) := by
  rw [program, Method.link_bind]
  exact (loop_within v src hp hb xs _ i _).bind (m := 0) fun _ => Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Adaptive
