import Engine.Basic
import MachineKit.FunctionPlans

/-! Ordinary folds and iterates can use separately planned traversals as
their bodies. The allowance includes one step per outer iteration, even
when the inner input is empty. -/
namespace Bench.NestedPlans

theorem accumulate (xs : List Nat) (s : Nat) : xs.foldl (· + ·) s = s + xs.sum := by
  induction xs generalizing s <;> simp [*, Nat.add_assoc]

def repeated (x : List Nat × Nat) := (fun s => x.1.foldl (· + ·) s)^[x.2] 0

theorem formula (x : List Nat × Nat) : repeated x = x.2 * x.1.sum := by
  rcases x with ⟨xs, n⟩
  simp only [repeated]
  induction n <;> simp [*, Function.iterate_succ_apply', Nat.succ_mul, accumulate]

build_all repetitions within (fun x => x.2 * (x.1.length + 1)) for repeated from formula

def total (x : List Nat × List Nat) :=
  x.1.foldl (fun s i => x.2.foldl (fun t j => t + i + j) s) 0

theorem inner (ys : List Nat) (s i : Nat) :
    ys.foldl (fun t j => t + i + j) s = s + ys.length * i + ys.sum := by
  induction ys generalizing s <;> simp [*, Nat.succ_mul]
  omega

theorem allPairs (x : List Nat × List Nat) :
    total x = x.2.length * x.1.sum + x.1.length * x.2.sum := by
  rcases x with ⟨xs, ys⟩
  suffices ∀ s, xs.foldl (fun s i => ys.foldl (fun t j => t + i + j) s) s =
      s + ys.length * xs.sum + xs.length * ys.sum by simpa [total] using this 0
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro s
    rw [List.foldl_cons, ih]
    simp [inner, Nat.mul_add, Nat.succ_mul]
    omega

build_all nested within (fun x => x.1.length * (x.2.length + 1)) for total from allPairs

/--
error: While checking the time estimate
cannot bound the charge input.1.length by input.1.length * input.2.length. Give a Dominated proof with .within
-/
#guard_msgs in
build_all underpaid within (fun x => x.1.length * x.2.length) for total from allPairs

end Bench.NestedPlans
