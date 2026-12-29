import BlockFlow.Ipm.Nonlinear.Reachable.Schedule
import BlockFlow.Ipm.Nonlinear.Stage.PublicFee
import BlockFlow.Ipm.Nonlinear.Adaptive.Services

/-! # Reachable phase indices on arbitrary input tapes -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

def index : State I → ℕ
  | .finished _ => 0
  | .active p _ _ => Stage.phaseIndex p

def Live (d : Problem I) (n : ℕ) (s : State I) : Prop :=
  Reachable.GammaInv d.schedule s ∧ index s + n ≤ actionLimit d.schedule

theorem initial_live (d : Problem I) : Live d (actionLimit d.schedule) (Work.initial d).val :=
  ⟨Reachable.initial_inv d, by change 0 + _ ≤ _; omega⟩

-- Sketch: A boundary increments the index by at most one.
-- Switching from penalty to objective resets the index.
theorem stage_index (p : Phase) (s : IpmState I) {t : State I} (ht : Raw.stage d p s = some t) :
    index t ≤ Stage.phaseIndex p + 1 := by
  cases p <;> simp only [Raw.stage] at ht
  · split at ht <;> cases ht <;> simp [index, Stage.phaseIndex]
  · split at ht
    · split at ht <;> cases ht <;> simp [index, Stage.phaseIndex]
    · contradiction

theorem advance (src : CutSource d a) (xs : List ℕ) (i : ℕ) (s t : State I)
    (ht : (BinaryReplay.run xs (Tape.Installed.stepM src s) i).1 = some t) :
    index t ≤ index s + 1 := by
  cases s with
  | finished o =>
    change some (State.finished o) = some t at ht
    cases ht
    exact Nat.le_succ _
  | active p r s =>
    cases r with
    | zero => exact stage_index (d := d) p s ht
    | succ r =>
      rw [Tape.Installed.stepM, run_map] at ht
      obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp ht
      exact Nat.le_succ _

theorem next_live (src : CutSource d a) (xs : List ℕ) (i n : ℕ) (s t : State I)
    (hs : Live d (n+1) s) (ht : (BinaryReplay.run xs (Tape.Installed.stepM src s) i).1 = some t) :
    Live d n t := by
  have hi := advance src xs i s t ht
  have hk := hs.2
  refine ⟨?_,by omega⟩
  rw [run_value] at ht
  exact BinaryReplay.sound (Reachable.stepM_preserves src s hs.1) _ t ht

end BlockFlow.Ipm.Nonlinear.Execution
