import Engine.Basic
import MachineKit.FunctionPlans

/-! One recursive plan can be called under arithmetic and inside another
iteration. Subtraction makes the order of unwinding observable. -/
namespace Bench.Recursion
open Engine

def zig : Nat → Nat
  | 0 => 0
  | n + 1 => n + 1 - zig n

theorem adjacent (n : Nat) : zig n + zig (n + 1) = n + 1 := by
  have le : zig n ≤ n := by cases n <;> simp [zig]
  exact Nat.add_sub_of_le (Nat.le_succ_of_le le)

def plan : Algorithm zig :=
  Algorithm.descent zig (0 < ·) (fun _ => 0) (· - 1) id Nat.sub id
    (by intro x h; simp [Nat.eq_zero_of_le_zero (le_of_not_gt h), zig])
    (by intro x h; cases x <;> simp_all [zig])
    (by intro x h; exact Nat.sub_lt h (by decide))

attribute [local function_plan] plan

def consecutive (n : Nat) := zig n + zig (n + 1)
theorem sum (n : Nat) : consecutive n = n + 1 := adjacent n

build_all twice within id for consecutive from sum

def rows (x : Nat × Nat) := (fun k => zig x.2 + k)^[x.1] 0
theorem row_sum (x : Nat × Nat) : rows x = x.1 * zig x.2 := by
  rcases x with ⟨n, m⟩
  change (fun k => zig m + k)^[n] 0 = n * zig m
  induction n with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, Nat.succ_mul, Nat.add_comm]

build_all many within (fun x => x.1 * (x.2 + 1)) for rows from row_sum

end Bench.Recursion
