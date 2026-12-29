import BlockFlow.Ipm.Nonlinear.Execution.Action

/-! # Compose arithmetic actions on every adaptive path -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

variable (c : Costs I) (f : Refinement I) (src : CutSource d a)

noncomputable def iterate (d : Problem I) (initial : Stage.Params I ℝ) (xs : List ℕ) :
    ℕ → ℕ → State I → Code (Reply (State I))
  | 0, i, s => pure (some s,i)
  | n+1, i, s => do
    let z ← action c f d initial xs i s
    match z.1 with
    | none => pure (none,z.2)
    | some u => iterate d initial xs n z.2 u

local notation "start" => Stage.Params.ofReal d.schedule.initial

theorem iterate_eq (hf : Correct f src) (xs : List ℕ) (n i : ℕ) (s : State I) (hs : Live d n s) :
    observe (iterate c f d start xs n i s) = BinaryReplay.run xs (runM src n s) i := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    rw [iterate, observe_bind, action_eq c f src hf xs i s hs.1, runM, run_bind]
    cases ht : (BinaryReplay.run xs (Tape.Installed.stepM src s) i).1 with
    | none => rfl
    | some t => exact ih _ _ (next_live src xs i n s t hs ht)

-- Sketch: The exact scalar service determines the successor of
-- each action. Transfer the schedule invariant to that successor
-- before using the induction hypothesis for the suffix.
theorem iterate_within (hf : Correct f src) {hCost T b : ℕ} (hc : c.Priced hCost T)
    (hb : Bounded f d hCost b) (xs : List ℕ) (n i : ℕ) (s : State I) (hs : Live d n s) :
    (iterate c f d start xs n i s).Within (opFee hCost) (n * (Stage.publicFee d T + b)) := by
  induction n generalizing s i with
  | zero => rw [iterate]; exact Method.within_pure _ _
  | succ n ih =>
    rw [iterate, Nat.succ_mul, Nat.add_comm]
    refine (action_within c f hc hb start xs i _ s hs).bind_ensures (determined _) ?_
    intro z he
    subst z
    rw [action_eq c f src hf xs i s hs.1]
    cases ht : (BinaryReplay.run xs (Tape.Installed.stepM src s) i).1 with
    | none => exact Method.within_pure _ _
    | some t => exact ih _ _ (next_live src xs i n s t hs ht)

end BlockFlow.Ipm.Nonlinear.Execution
