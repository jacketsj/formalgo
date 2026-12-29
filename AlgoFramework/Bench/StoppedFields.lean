import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! A scalar condition observes all coordinates. The source proof counts
genuine steps, even when the remaining iterations leave the state fixed. -/
namespace StoppedFields
open Engine Coordinates

abbrev Input := Nat × Nat × List Nat
abbrev State (x : Input) := Fin (x.1+1) → Nat

def init (x : Input) : State x := vector (x.1+1) x.2.2
def next (x : Input) (v : State x) : State x := fun i => v i + 1
def more (x : Input) (v : State x) := (∑ i, v i) < x.2.1
instance (x : Input) (v : State x) : Decidable (more x v) := by unfold more; infer_instance

def result (x : Input) :=
  materialize (History.runWhile (more x) (next x) (init x) x.2.1)

def work (x : Input) := (x.1+1) * (x.2.1+1)

def goal (x : Input) (r : List Nat) :=
  r.length = x.1+1 ∧
  x.2.1 ≤ ∑ i, vector (x.1+1) r i ∧
  ∃ k ≤ x.2.1, ∀ i, vector (x.1+1) r i = init x i + k

theorem ok (x : Input) : goal x (result x) := by
  have h := History.runWhile_deadline (more x) (next x) (init x) x.2.1
    (fun k v => ∀ i, v i = init x i + k) (fun _ => rfl)
    (by intro k _ s hs _ i; simp [next, hs, Nat.add_assoc])
    (by
      intro s hs
      have le := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (0 : Fin (x.1+1)))
      exact not_lt.mpr ((Nat.le_add_left _ _).trans ((hs 0).ge.trans le)))
  simp only [goal, result, length_materialize, vector_materialize, true_and]
  exact ⟨not_lt.mp h.1, h.2⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
build_all verified within work for result from ok
#machine_check verified.word
#machine_check verified.integer
#machine_check verified.real
end StoppedFields
