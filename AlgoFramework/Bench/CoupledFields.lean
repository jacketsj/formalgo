import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! Two initializers read a named input, both updated fields use both
old vectors, and two named projections observe the same history. -/
namespace CoupledFields
open Engine Coordinates
structure Input where
  rounds : Nat
  size : Nat
  left : List Nat
  right : List Nat

abbrev State (x : Input) := (Fin x.size → Nat) × (Fin x.size → Nat)

def init (x : Input) : State x := (vector x.size x.left, vector x.size x.right)

def step (x : Input) (v : State x) : State x :=
  (fun i => max (v.1 i) (v.2 i), fun i => min (v.1 i) (v.2 i))

def history (x : Input) := History.atStep (step x) (init x) x.rounds

def upper (x : Input) := (history x).1

def lower (x : Input) := (history x).2

def result (x : Input) := (materialize (upper x), materialize (lower x))

def work (x : Input) := (x.rounds + 1) * (x.size + 1)

def valid (x : Input) (out : List Nat × List Nat) :=
  out.1.length = x.size ∧ out.2.length = x.size ∧
  ∀ i : Fin x.size, vector x.size out.1 i + vector x.size out.2 i =
    vector x.size x.left i + vector x.size x.right i

theorem ok (x : Input) : valid x (result x) := by
  simp only [valid, result, upper, lower, history, length_materialize, vector_materialize, true_and]
  intro i
  exact History.fixed (next := step x) (init := init x)
    (observe := fun s => s.1 i + s.2 i) (fun s => by simp [step, max_add_min]) x.rounds

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
build_all verified within work for result from ok
#machine_check verified.word
#machine_check verified.integer
#machine_check verified.real
end CoupledFields
