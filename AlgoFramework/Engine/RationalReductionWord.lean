import Engine.RationalReduction
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! The ordinary region compiler places binary gcd and both quotient
passes with retained scalar fields. No recursive stack or heap payload
is needed by the reduction algorithm. -/

namespace Engine.RationalWords
open MachineKit.Control

instance : Growth reduceWork := by unfold reduceWork; infer_instance
attribute [charge_atom] reduceWork

theorem reduceSolves : reducePlan.kernel.Solves (fun x y => y = encode (decode x)) reduceWork :=
  (reducePlan.correct.refine (fun x _ hy => hy.trans (reduce_eq x))).bound reducePlan_cost

def reduceTree : InvariantProgram reducePlan.kernel := .infer _

noncomputable def reduceCode := compile_invariant_region(reduceTree)
noncomputable def cachedReduceTree : InvariantProgram reducePlan.kernel := .cached reduceCode reduceTree

build_word reduceCompiled from (Mobile.certificate reduceCode reduceSolves)

end Engine.RationalWords
