import BlockFlow.Impl.Fair.UpdateRows

/-! Compile a fixed local formula once per sparse row. -/

namespace BlockFlow.Impl.Fair.UpdateRows
open Engine.RationalWords MachineKit.Control

instance : Growth work := RegisterBatch.buildGrowth 6 6
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 6 6 field observe instruction fieldBound observeBound defaultBound

-- The retained allocation encloses two nested arithmetic loops.
set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.UpdateRows
