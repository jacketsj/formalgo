import Engine.Basic
import MachineKit.FunctionPlans

/-! An input-dependent test determines whether a priced traversal occurs.
The declared charge vanishes on both alternatives that skip the traversal. -/
namespace Bench.ConditionalCost
open Engine

abbrev Input := Nat × Nat × Nat

def increase (n : Nat) := (fun k : Nat => k + 1)^[n] 0

theorem increase_ok (n : Nat) : increase n = n := by
  induction n <;> simp_all [increase, Function.iterate_succ_apply']

def selected (x : Input) :=
  if x.1 = 0 then
    if x.2.1 = 0 then increase x.2.2 else x.2.2
  else 0

def price (x : Input) :=
  if x.1 = 0 then
    if x.2.1 = 0 then x.2.2 else 0
  else 0

theorem selected_ok (x : Input) : selected x = if x.1 = 0 then x.2.2 else 0 := by
  simp [selected, increase_ok]

build_all selectedAll within price for selected from selected_ok

theorem paid : (Kernel.call selected price).Solves
    (fun x y => y = if x.1 = 0 then x.2.2 else 0) (fun x => price x + 1) :=
  fun x => Kernel.meets_call (selected_ok x)

build_all callAll from paid

end Bench.ConditionalCost
