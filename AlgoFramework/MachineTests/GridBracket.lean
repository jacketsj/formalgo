import Engine.GridBracket
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! The natural midpoint is a bounded increment of a changing lower
endpoint. This example exercises the quotient's numerator room proof
through the word compiler's dynamic iteration-growth analysis. -/

namespace GridBracketTest
open Engine

def approach (x : Nat × Nat × Nat) : Nat :=
  Nat.iterate (fun s => s + (x.1 - s) / 2) x.2.1 x.2.2

theorem correct : Method.FunctionSolves approach
    (fun x r => r = approach x ∧ r ≤ max x.1 x.2.2) := by
  intro x
  refine ⟨rfl, ?_⟩
  unfold approach
  induction x.2.1 with
  | zero => exact le_max_right _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    omega

build_word compiled from correct
#machine_check compiled

end GridBracketTest
