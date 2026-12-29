import Engine.Basic
import MachineKit.FunctionPlans

/-! The bound on a named charge belongs to the original request type.
Changing the representation of the items must preserve both the exact
charge and its size proof, including inside an arithmetic expression. -/
namespace Bench.ChargeTransport
open Engine

abbrev Requests := List (Nat × Option Nat)

@[local charge_atom] def visits (xs : Requests) :=
  xs.foldr (fun _ n => n + 1) 1

theorem visits_eq (xs : Requests) : visits xs = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

local instance : PolynomialIn List.length visits where
  bound := ⟨1,1,fun xs => by simp [visits_eq]⟩

theorem observe : (Kernel.act (fun xs : Requests => xs.length)).Solves
    (fun xs n => n = xs.length) (fun xs => 2 * visits xs + 1) := by
  intro xs
  exact ⟨_,1,⟨rfl,rfl⟩,rfl,Nat.le_add_left 1 (2 * visits xs)⟩

build_all observed from observe
#machine_check observed.word
#machine_check observed.integer
#machine_check observed.real

end Bench.ChargeTransport
