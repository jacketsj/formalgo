import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! Equal initial values can have different updates. In a nested loop
the index of the inner update can contribute to the outer state. -/
namespace NestedFields
open Engine Coordinates

abbrev Input := Nat × Nat
abbrev State (x : Input) := (Fin x.1 → Nat) × (Fin x.1 → Nat)

def initial (x : Input) : State x := (fun _ => 0, fun _ => 0)
def advance (x : Input) (s : State x) : State x :=
  (fun i => s.1 i + i.val, fun i => s.2 i + 1)

def result (x : Input) :=
  let z := History.atStep (advance x) (initial x) x.2
  (materialize z.1, materialize z.2)

def work (x : Input) := (x.1+1)*(x.2+1)

def goal (x : Input) (z : List Nat × List Nat) :=
  z.1.length = x.1 ∧ z.2.length = x.1 ∧
    ∀ i, vector x.1 z.1 i = x.2 * i.val ∧ vector x.1 z.2 i = x.2

theorem ok (x : Input) : goal x (result x) := by
  simp only [goal, result, length_materialize, vector_materialize, true_and]
  let P (k : Nat) (s : State x) := ∀ i, s.1 i = k * i.val ∧ s.2 i = k
  refine History.invariant (P := P) ?_ ?_ x.2 le_rfl
  · simp [P, initial]
  · intro k _ s hs i
    simp [advance, (hs i).1, (hs i).2, Nat.succ_mul]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
build_all verified within work for result from ok
#machine_check verified.word
#machine_check verified.integer
#machine_check verified.real
end NestedFields
