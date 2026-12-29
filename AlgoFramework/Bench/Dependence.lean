import Engine.Basic
import MachineKit.FunctionPlans

/-! The first two fields trade places while the third uses both of
them. Duplicating the same changing value into its own update would
instead allow exponential growth. -/
namespace Bench.Dependence

def next (x : Nat × Nat × Nat) := (x.2.1 + 1, x.1, x.2.2 + x.1 * x.2.1)

def joint (n : Nat) := next^[n] (0, 0, 0)

theorem counted (n : Nat) : (joint n).1 + (joint n).2.1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold joint
    rw [Function.iterate_succ_apply']
    change (joint n).2.1 + 1 + (joint n).1 = n + 1
    omega

build_all mixed within (fun n => n) for joint from counted

def scaled (x : Nat × Nat) := (fun s : Nat => s + s)^[x.1] x.2

theorem increases (x : Nat × Nat) : x.2 ≤ scaled x := by
  rcases x with ⟨n, k⟩
  simp only [scaled]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/--
error: While compiling the implementation
both summands in input.1.2 + input.1.2 may depend on earlier results
-/
#guard_msgs in
build_all exponential for scaled from increases

end Bench.Dependence
