import BlockFlow.Impl.Fair.WeightLayout
import BlockFlow.Impl.Fair.UpdateGather
import BlockFlow.Impl.Fair.UpdateRowsWord
import MachineKit.MobileFirst

/-! Arithmetic subprograms retaining the loop state across each row. -/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords MachineKit.Control

noncomputable def gatherTree :
    InvariantProgram ((SegmentSums.plan.first UpdateWords.Static).first Carry).kernel :=
  UpdateWords.gatherTree.first Carry

noncomputable def rowTree : InvariantProgram
    ((UpdateRows.plan.prepare UpdateWords.second).first Carry).kernel :=
  ((.thenDo (.infer _) UpdateRows.tree : InvariantProgram
    (UpdateRows.plan.prepare UpdateWords.second).kernel)).first Carry

noncomputable def gatherCode := UpdateWords.gatherCode.first Carry

private noncomputable def rowBaseTree :
    InvariantProgram (UpdateRows.plan.prepare UpdateWords.second).kernel :=
  .thenDo (.infer _) (.cached UpdateRows.code UpdateRows.tree)

set_option maxHeartbeats 4000000 in
-- Combine the row preparation with the cached signed-row update before framing.
set_option synthInstance.maxSize 16384 in
private noncomputable def rowBaseCode := compile_invariant_region(rowBaseTree)

noncomputable def rowCode := rowBaseCode.first Carry

end BlockFlow.Impl.Fair.WeightLoop
