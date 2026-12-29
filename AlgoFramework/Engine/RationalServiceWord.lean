import Engine.RationalService
import Engine.RationalArithmeticWord

/-! A single checked arithmetic service region accepts the finite
operation tag and the two signed ratio operands. Unsupported tags
return failure. Its metered cost retains the logarithmic gcd and
software quotient charges in every branch. -/

namespace Engine.RationalWords.Service
open MachineKit.Control

instance : Growth work := by unfold work binaryWork bits FixedGrid.magnitude; infer_instance
attribute [charge_atom] work

theorem solves : plan.kernel.Solves (fun x y => y = reply x) work := plan.correct.bound plan_cost

def tree : InvariantProgram plan.kernel := .infer _

noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.Service
