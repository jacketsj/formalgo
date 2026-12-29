import Engine.RationalGuard

/-! The guarded rational service has its own checked word implementation,
including both input checks and the output check. -/

namespace Engine.RationalWords.Guard
open MachineKit.Control

instance : Growth work := by unfold work cap; infer_instance
attribute [charge_atom] work

theorem solves : plan.kernel.Solves (fun x y => y = run x) work := plan.correct.bound plan_cost

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) (Service.cachedTree.first Input)) (.infer _)

noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.Guard
