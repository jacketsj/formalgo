import Engine.Basic
import MachineKit.FunctionPlans
/-! Reuse a complete loop theorem at two different inputs. A cheaper
implementation of the specification exists, but the selected implementation
must account for the actual work of both invocations. -/
open Engine
namespace Bench.Reuse
abbrev Input := Nat × Nat
abbrev State := Nat × Nat × Nat

def product (x : Input) := x.1 * x.2
def start (x : Input) : State := (x.1, x.2, 0)
def more (s : State) := 0 < s.1
def step (s : State) : State := (s.1 - 1, s.2.1, s.2.1 + s.2.2)
def last (s : State) := s.2.2

theorem compute :
    (Kernel.recurrence start more (Kernel.act step) last).RunsIn
      (fun x y => y = product x) Prod.fst := by
  apply Kernel.runs_recurrence_action start more step last
    (fun x s => s.1 * s.2.1 + s.2.2 = product x) (fun _ s => s.1)
  · simp [start, product]
  · rintro x ⟨k, b, z⟩ eq h
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ k => simpa [step, Nat.succ_mul, Nat.add_assoc] using eq
  · intro x s h stop
    have hz := Nat.eq_zero_of_not_pos stop
    simpa [hz, last] using h

def pairCost (x : Input) := product x + product x.swap
theorem formula (x : Input) : pairCost x = 2 * (x.1 * x.2) := by
  rw [Nat.two_mul]
  simp [pairCost, product, Nat.mul_comm]

attribute [local function_plan] compute
build_all twice within (fun x => x.1 + x.2) for pairCost from formula
/--
error: While checking the time estimate
cannot bound the charge input.1 by 0. Give a Dominated proof with .within
-/
#guard_msgs in
build_all tooFast within (fun _ => 0) for pairCost from formula
end Bench.Reuse
