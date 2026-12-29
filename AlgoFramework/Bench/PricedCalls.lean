import Engine.Basic
import MachineKit.FunctionPlans

/-! Compare a nested loop and a priced scan with their declared
mathematical budgets. A false price must be rejected. -/
namespace Bench.PricedCalls
open Engine

abbrev X := List Nat × Nat
abbrev S := List Nat × Nat × Nat
def initial (x : X) : S := (x.1, x.2, 0)
def more (s : S) := 0 < s.2.1
def advance (s : S) : S := (s.1, s.2.1 - 1, s.1.foldl (· + ·) s.2.2)
def finish (s : S) := s.2.2
def fee (s : S) := s.1.length
def rank (_ : X) (s : S) := s.2.1 * (s.1.length + 1)
def inv (x : X) (s : S) := s.1 = x.1 ∧ s.2.2 + s.2.1 * x.1.sum = x.2 * x.1.sum

theorem formula (xs : List Nat) (n : Nat) : xs.foldl (· + ·) n = n + xs.sum := by
  induction xs generalizing n <;> simp [*, Nat.add_assoc]

theorem solution : (Kernel.iterateCalls initial (fun _ => 0) more advance fee finish).RunsIn
    (fun x y => y = x.2 * x.1.sum) (fun x => 0 + rank x (initial x)) := by
  apply Kernel.runs_calls _ _ _ _ _ _ inv rank
  · simp [inv, initial]
  · rintro x ⟨xs, n, s⟩ ⟨hx, hs⟩ ha
    change xs = x.1 at hx
    subst xs
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ ha)
    | succ n =>
      simp [advance, fee, rank, inv, formula, Nat.succ_mul] at *
      omega
  · intro x s h hn
    have hz : s.2.1 = 0 := Nat.eq_zero_of_not_pos hn
    simpa [finish, hz] using h.2

build_all repeated within (fun x => x.2 * (x.1.length + 1)) from solution

def total (a : List Nat) := a.foldl (· + ·) 0

theorem paid (price : List Nat → Nat) : (Kernel.call total price).Solves
    (fun x y => y = x.sum) (fun x => price x + 1) :=
  fun x => Kernel.meets_call (by simp [total, formula])

build_all basicCall from (paid List.length)

/-- error: cannot bound the charge input.length by 0. Give a Dominated proof with .within -/
#guard_msgs in
build_all insufficient from (paid (fun _ => 0))

end Bench.PricedCalls
