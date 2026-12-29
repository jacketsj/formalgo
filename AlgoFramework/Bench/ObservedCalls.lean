import Engine.Call
import Mathlib.Algebra.Group.Nat.Defs

/-! A loop may keep a collection of rows and revisit just one of them.
The price of a pass includes the selected row, even when other rows
are much longer. -/
namespace Bench.ObservedCalls
open Engine

abbrev Rows := List (List Nat)
abbrev Input := Rows × Nat
abbrev State := Rows × Nat × Nat

def selected (xs : Rows) := (xs[0]?).getD []
def start (x : Input) : State := (x.1, x.2, 0)
def more (s : State) := s.2.1 ≠ 0
def step (s : State) : State := (s.1, s.2.1 - 1, (selected s.1).foldl (· + ·) s.2.2)
def fee (s : State) := (selected s.1).length
def work (x : Input) := x.2 * ((selected x.1).length + 1)
def goal (x : Input) (out : Nat) := out = x.2 * (selected x.1).sum

private theorem add_batch (row : List Nat) (r : Nat) :
    row.foldl (· + ·) r = r + row.sum := by
  induction row generalizing r <;> simp [*, Nat.add_assoc]

theorem ok : (Kernel.iterateCalls start (fun _ => 0) more step fee (fun s => s.2.2)).RunsIn
    goal (fun x => 0 + work x) := by
  let inv (x : Input) (s : State) :=
    s.2.2 + s.2.1 * (selected s.1).sum = x.2 * (selected x.1).sum
  let rank (_ : Input) (s : State) := s.2.1 * ((selected s.1).length + 1)
  refine Kernel.runs_calls start _ more step fee _ inv rank ?_ ?_ ?_
  · simp [start, inv]
  · rintro x ⟨rows, n, r⟩ hi hg
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [rank, fee, step, inv, Nat.add_sub_cancel, Nat.succ_mul, add_batch] at hi ⊢
      omega
  · intro x s h g
    simp [more] at g
    simpa [goal, inv, g] using h

end Bench.ObservedCalls
