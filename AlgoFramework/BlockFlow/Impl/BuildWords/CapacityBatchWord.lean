import BlockFlow.Impl.BuildWords.CapacityBatch

/-! Checked fixed-length capacity residual batch. -/
namespace BlockFlow.Impl.BuildWords.CapacityBatch
open Engine.RationalWords MachineKit.Control

instance : Growth work := RowBatch.buildGrowth size view rowSize_metric
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RowBatch.buildTree size term view restore post (fun _ _ => rfl)

set_option maxHeartbeats 20000000 in
-- The exact guarded operations are nested in the retained batch frame.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

theorem solves : plan.kernel.Solves (fun x y => y = build x) work := plan.correct

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.CapacityBatch
