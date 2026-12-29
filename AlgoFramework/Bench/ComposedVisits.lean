import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! Preserve an immutable input through separate initialization, iteration
and reduction functions. The final reduction uses a carried dimension. -/
namespace ComposedVisits
open Engine

abbrev Input := Nat × Nat × List Nat
abbrev State := Input × List Nat

def start (x : Input) : State := (x, List.replicate x.2.1 0)

def step (z : State) : State :=
  let j := Coordinates.read z.1.2.2 0
  (z.1, Coordinates.increment z.2 j)

def finish (z : State) : List Nat × Nat :=
  (z.2, IndexFold.sum z.1.2.1 (Coordinates.read z.2))

def result (x : Input) := finish (History.atStep step (start x) x.1)

def goal (x : Input) (out : List Nat × Nat) :=
  out.1.length = x.2.1 ∧ out.2 = ∑ i : Fin x.2.1, Coordinates.vector x.2.1 out.1 i

theorem ok (x : Input) : goal x (result x) := by
  let y := History.atStep step (start x) x.1
  have h : y.1 = x :=
    History.fixed (observe := Prod.fst) (next := step) (init := start x) (fun _ => rfl) x.1
  change goal x (finish y)
  unfold goal finish
  simp only [h, IndexFold.sum_fin, Coordinates.read_val, and_true]
  exact History.fixed (observe := fun z => z.2.length) (next := step) (init := start x)
    (fun z => by simp [step]) x.1 |>.trans (List.length_replicate)

def work (x : Input) := x.1 + x.2.1

set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
build_all derived within work for result from ok
#machine_check derived.word
#machine_check derived.integer
#machine_check derived.real

end ComposedVisits
