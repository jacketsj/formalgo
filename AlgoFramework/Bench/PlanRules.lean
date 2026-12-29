import Engine.Basic
import MachineKit.FunctionPlans

/-! Replace a function inside a caller, keeping its statement and estimate.
The same program can be built with different plans in different sections. -/
namespace Bench.PlanRules
open Engine

def measure (xs : List Nat) := xs.sum

def byFold : Algorithm measure :=
  (Algorithm.fold (· + ·) 0).congr (fun _ => List.sum_eq_foldl_nat.symm)

def byReverse : Algorithm measure :=
  ((Algorithm.reverse Nat).thenDo byFold).congr (fun _ => by simp [measure])

def combined (x : List Nat × List Nat) := measure x.2 + measure x.1

theorem claim (x : List Nat × List Nat) : combined x = (x.2 ++ x.1).sum := by
  simp [combined, measure]

section
attribute [local function_plan] byFold
build_all forward within (fun x => x.1.length + x.2.length) for combined from claim
end

section
attribute [local function_plan] byReverse
build_all backward within (fun x => x.1.length + x.2.length) for combined from claim
end

theorem backwardEq : byReverse.kernel.Solves (fun x y => measure x = y) byReverse.cost :=
  byReverse.correct.refine (fun _ _ h => h.symm)

section
attribute [local function_plan] backwardEq
build_all equality within (fun x => x.1.length + x.2.length) for combined from claim
end

/-- The initializer and the following traversal share the input. -/
def touched (xs : List Nat) :=
  xs.foldl (fun s i => s.set i 1) (List.replicate xs.length 0)

theorem size (xs : List Nat) : (touched xs).length = xs.length := by
  have keep (l s : List Nat) : (l.foldl (fun a i => a.set i 1) s).length = s.length := by
    induction l generalizing s <;> simp [*]
  simp [touched, keep]

build_all allocated within (fun x => x.length) for touched from size

end Bench.PlanRules
