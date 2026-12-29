import BlockFlow.Impl.BuildWords.CoefficientBatch

/-! Checked reusable scratch-register batch, instantiated with the
actual local coefficient and auxiliary f0 arithmetic. -/
namespace BlockFlow.Impl.BuildWords.CoefficientBatch
open Engine.RationalWords MachineKit.Control

instance : Growth work := RegisterBatch.buildGrowth 10 19
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 10 19 field observe CoefficientTape.instruction fieldBound observeBound defaultBound

set_option maxHeartbeats 20000000 in
-- Lower the nested tape controller within the single scratch register bank.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  RegisterBatch.buildSolves 10 19 field observe CoefficientTape.instruction

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.CoefficientBatch
