import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! A single observable column of an iteration can share a producer
with private columns. Named parameters can contain separately priced
scalar operations, both in the algorithm and its time bound. -/
namespace Bench.ColumnView
open Engine

abbrev Input := Nat × Nat × List Nat
def width (x : Input) := x.1 + 1
def lengthHint (x : Input) := x.2.1 + 1
def passes (x : Input) := (Nat.log2 (lengthHint x) + 1) * (x.1 + 1)
abbrev Column (x : Input) := Fin (width x) → Nat
abbrev State (x : Input) := Column x × Column x

def advance (x : Input) (s : State x) : State x :=
  (s.2, fun i => s.1 i + 1)

def start (x : Input) : State x := (fun _ => 1, fun _ => 0)
def run (x : Input) (k : Nat) := History.atStep (advance x) (start x) k
def result (x : Input) : Column x := (run x (passes x)).2

theorem bound (x : Input) : ∀ i, result x i ≤ passes x + 1 := by
  have aux (k : Nat) : ∀ i, (run x k).1 i ≤ k + 1 ∧ (run x k).2 i ≤ k + 1 := by
    induction k with
    | zero => intro i; exact ⟨Nat.le_refl _, Nat.zero_le _⟩
    | succ k ih =>
      intro i
      have h := ih i
      have step : run x (k+1) = advance x (run x k) := History.atStep_succ ..
      rw [step]
      dsimp [advance]
      omega
  exact fun i => (aux _ i).2

def time (x : Input) := (passes x + 1) * (width x + 1)
set_option maxHeartbeats 8000000 in
build_all oneColumn within time for result from bound
#machine_check oneColumn.word
#machine_check oneColumn.integer
#machine_check oneColumn.real

end Bench.ColumnView
