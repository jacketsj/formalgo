import BlockFlow.Impl.Fair.WeightSolvePlan

/-! Seed the initial arrays and divide the retained sum with a guarded scan. -/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.RationalWords MachineKit.Control

noncomputable def initTree : InvariantProgram initPlan.kernel := .infer _

noncomputable def finishTree : InvariantProgram finishPlan.kernel :=
  .thenDo (.thenDo (.infer _) (ZipFold.tree.first Mask)) (.infer _)

set_option maxHeartbeats 20000000 in
-- Initialize all state columns while retaining the static graph.
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 16384 in
noncomputable def initCode := compile_invariant_region(initTree)

set_option maxHeartbeats 20000000 in
-- Lower divisor materialization and the full aligned division pass.
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 16384 in
noncomputable def finishCode := compile_invariant_region(finishTree)

end BlockFlow.Impl.Fair.WeightLoop.Solve
