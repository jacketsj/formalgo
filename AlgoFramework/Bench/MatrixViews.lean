import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! Rectangular outputs preserve both dimensions. The signed iteration
reads the previous matrix while writing both projections of its successor. -/
namespace Bench.MatrixViews
open Engine

abbrev Input := Nat × Nat × Nat × List Nat
abbrev rows (x : Input) := x.1
abbrev cols (x : Input) := x.2.1
abbrev ticks (x : Input) := x.2.2.1

def data (x : Input) := Rectangle.matrix (rows x) (cols x) x.2.2.2

def transpose (x : Input) : Fin (cols x) → Fin (rows x) → Nat :=
  fun i j => data x j i

theorem entry (x : Input) : ∀ i j, transpose x i j = data x j i := fun _ _ => rfl

def area (x : Input) := (rows x + 1) * (cols x + 1)
build_all transposed within area for transpose from entry
#machine_check transposed.word

abbrev State (x : Input) := Fin (rows x) → Fin (cols x) → Int

def initial (x : Input) : State x :=
  fun i j => (data x i j : Int) - j.val

def advance (x : Input) (s : State x) : State x := fun i j => s i j + 1

def result (x : Input) := History.atStep (advance x) (initial x) (ticks x)

theorem exactResult (x : Input) :
    ∀ i j, result x i j = initial x i j + ticks x := by
  intro i j
  unfold result
  generalize ticks x = t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [History.atStep_succ, advance, ih]
    simp [add_assoc]

def time (x : Input) := area x * (ticks x + 1)

-- The two dependent signed projections are compiled and checked together.
set_option maxHeartbeats 8000000 in
build_all updated within time for result from exactResult
#machine_check updated.word
#machine_check updated.integer
#machine_check updated.real

end Bench.MatrixViews
