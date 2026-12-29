import Engine.Library.DivisionLoop
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! Stackless division is available as an ordinary checked machine
region, so callers may retain scalar data or compose additional
loops and array traversals without allocating a recursion stack. -/

namespace Engine.Library.DivisionLoop
open MachineKit.Control

def work (x : Nat × Nat) : Nat := 4 * x.1.log2 + 6

theorem cost_le (x : Nat × Nat) : quotient.cost x ≤ work x := by
  have h := quotient_cost_le x.1 x.2
  change quotient.cost x ≤ _ at h
  unfold work
  omega

instance : Growth work := by unfold work; infer_instance

attribute [charge_atom] work

theorem solves : quotient.kernel.Solves (fun x y => y = x.1 / x.2) work :=
  quotient.correct.bound cost_le

def tree : InvariantProgram quotient.kernel := .infer _

noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram quotient.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.DivisionLoop
