import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! A scalar reduction and a simultaneous replacement share the old
vector. A separate reduction at each coordinate would violate the
linear work bound per iteration. -/
namespace VectorChange

open Engine

def update (xs : List Nat) : List Nat :=
  let j := IndexFold.least xs.length fun k => (xs[k]?).getD 0
  (List.range xs.length).map fun i => (xs[i]?).getD 0 + (if j = i then 1 else 0)

def result (x : Nat × List Nat) : List Nat := update^[x.1] x.2

def spec (x : Nat × List Nat) (ys : List Nat) : Prop :=
  ys = update^[x.1] x.2 ∧ ys.length = x.2.length

theorem length_update (xs : List Nat) : (update xs).length = xs.length := by
  simp [update]

theorem length_iterate (xs : List Nat) (k : Nat) : (update^[k] xs).length = xs.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', length_update, ih]

theorem ok (x : Nat × List Nat) : spec x (result x) :=
  ⟨rfl, length_iterate _ _⟩

def work (x : Nat × List Nat) := x.1 * (x.2.length + 1)

set_option maxHeartbeats 5400000
set_option maxRecDepth 8192
build_all derived within work for result from ok
#machine_check derived.word
#machine_check derived.integer
#machine_check derived.real

end VectorChange
