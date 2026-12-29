import BlockFlow.Impl.BuildWords.CoefficientTape

/-! Checked fixed arithmetic tape, including allocation and initialization
of the two constant-sized local arrays. -/

namespace BlockFlow.Impl.BuildWords.CoefficientTape
open Engine.RationalWords MachineKit.Control

instance : Growth work := by unfold work Registers.Fixed.charge Guard.work Guard.cap; infer_instance
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  Registers.Fixed.tree Prod.fst 10 19 instruction register

set_option maxHeartbeats 20000000 in
-- Lower the two fixed table initializers and the checked register traversal.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

theorem solves : plan.kernel.Solves (fun x y => y = run x) work :=
  Registers.Fixed.program_solves Prod.fst 10 19 instruction register

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.CoefficientTape
