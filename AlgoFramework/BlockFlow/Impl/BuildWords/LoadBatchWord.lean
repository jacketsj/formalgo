import BlockFlow.Impl.BuildWords.LoadBatch

/-! Checked group residual construction with one shared flow table
and a single allocated result array. -/
namespace BlockFlow.Impl.BuildWords.LoadBatch
open Engine.RationalWords MachineKit.Control

instance : Growth work := RowBatch.buildGrowth size view rowSize_metric
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RowBatch.buildTree size term view restore post (fun _ _ => rfl)

set_option maxHeartbeats 20000000 in
-- The guarded arithmetic runs inside two retained indexed traversals.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

theorem solves : plan.kernel.Solves (fun x y => y = build x) work := plan.correct

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.LoadBatch
