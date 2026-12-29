import Engine.Basic
import MachineKit.FunctionPlans
/-! The choice of traversal and the evaluation of a condition are
independent planning decisions. -/
namespace Bench.BranchPlans
open Engine

def scan (xs : List Nat) := xs.foldl (· + ·) 0
theorem correct (xs : List Nat) : scan xs = xs.sum := List.sum_eq_foldl_nat.symm

def choose (x : Nat × List Nat × List Nat) :=
  if x.1 = 0 then scan x.2.1 else scan x.2.2
theorem spec (x : Nat × List Nat × List Nat) :
    choose x = (if x.1 = 0 then x.2.1 else x.2.2).sum := by
  unfold choose
  split <;> exact correct _
build_all conditional within (fun x => max x.2.1.length x.2.2.length)
  for choose from spec

def small (x : Nat × List Nat × List Nat) :=
  if scan x.2.1 ≤ x.1 then x.1 else scan x.2.2
theorem smallspec (x : Nat × List Nat × List Nat) :
    small x = if x.2.1.sum ≤ x.1 then x.1 else x.2.2.sum := by simp [small, correct]
build_all decision within (fun x => x.2.1.length + x.2.2.length)
  for small from smallspec

end Bench.BranchPlans
