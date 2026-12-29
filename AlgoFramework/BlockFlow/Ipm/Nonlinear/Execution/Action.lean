import BlockFlow.Ipm.Nonlinear.Execution.Exact
import BlockFlow.Ipm.Nonlinear.Execution.Invariant

/-! # Exact driver with a replaceable numerical refinement -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

abbrev Refinement (I : BlockInstance) := IpmState I → List ℕ → ℕ → Code (Reply (IpmState I))

variable (c : Costs I) (f : Refinement I) (src : CutSource d a)

def Correct : Prop :=
  ∀ (p : Phase) (r : ℕ) (s : IpmState I), Reachable.GammaInv d.schedule (.active p (r+1) s) →
    ∀ xs i, observe (f s xs i) = BinaryReplay.run xs (refineM src s) i

def Bounded (d : Problem I) (hCost b : ℕ) : Prop :=
  ∀ (p : Phase) (r : ℕ) (s : IpmState I), Reachable.GammaInv d.schedule (.active p (r+1) s) →
    ∀ xs i, (f s xs i).Within (opFee hCost) b

noncomputable def action (d : Problem I) (initial : Stage.Params I ℝ)
    (xs : List ℕ) (i : ℕ) : State I → Code (Reply (State I))
  | .finished o => pure (some (.finished o),i)
  | .active p 0 s => do
    let z ← (Stage.stageM d c.calls initial p s).link exact
    pure (z,i)
  | .active p (r+1) s => do
    let z ← f s xs i
    pure (z.1.map (.active p r), z.2)

theorem action_eq (hf : Correct f src) (xs : List ℕ) (i : ℕ) (s : State I)
    (hs : Reachable.GammaInv d.schedule s) :
    observe (action c f d (Stage.Params.ofReal d.schedule.initial) xs i s) =
      BinaryReplay.run xs (Tape.Installed.stepM src s) i := by
  cases s with
  | finished => rfl
  | active p r s =>
    cases r with
    | zero =>
      rw [action, observe_bind, observe_link,
        Stage.stageM_eval d c.valid c.ranks c.ranked c.calls c.correct, observe_pure]
      rfl
    | succ r =>
      rw [action, observe_bind, hf p r s hs, observe_pure, Tape.Installed.stepM, run_map]

theorem action_within {hCost T b : ℕ} (hc : c.Priced hCost T) (hf : Bounded f d hCost b)
    (initial : Stage.Params I ℝ) (xs : List ℕ) (i n : ℕ) (s : State I) (hs : Live d n s) :
    (action c f d initial xs i s).Within (opFee hCost) (Stage.publicFee d T + b) := by
  cases s with
  | finished => exact Method.within_pure _ _
  | active p r s =>
    cases r with
    | zero =>
      have hp : Stage.phaseIndex p ≤ actionLimit d.schedule :=
        (Nat.le_add_right _ n).trans hs.2
      rw [action]
      exact (link_exact_within (Stage.stageM_public_within d c.valid c.calls hCost T hc
        initial p s hp)).bind fun _ => Method.within_pure _ _
    | succ r =>
      rw [action, Nat.add_comm]
      exact (hf p r s hs.1 xs i).bind fun _ => Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Execution
