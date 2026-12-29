import BlockFlow.Impl.Finite.StageWords.Controller.SetupWork
import MachineKit.Retain

/-! Cached physical threshold setup regions. The two independently
owned seed/static inputs are copied with their explicit source
plan. Every output is produced by the actual setup arithmetic. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine MachineKit.Control

namespace Static
noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
end Static
namespace SeedFlow
noncomputable def tree : InvariantProgram plan.kernel := .infer _
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
end SeedFlow
namespace Seed
noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
end Seed

namespace Controller.Setup
noncomputable def staticPrepTree : InvariantProgram (Static.plan.prepare staticInput).kernel :=
  .thenDo (.infer _) (.cached Static.code Static.tree)
noncomputable def staticPrepCode := compile_invariant_region(staticPrepTree)
noncomputable def staticTree : InvariantProgram staticStage.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain staticPrepCode staticPrepTree Input)
noncomputable def seedTree : InvariantProgram seedStage.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain SeedFlow.code SeedFlow.tree SeedTail)
noncomputable def completeTree : InvariantProgram completeStage.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Seed.code Seed.tree Boundary.Env)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo staticTree seedTree) (.infer _)) completeTree
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 16384 in
noncomputable def code := compile_invariant_region(tree)
end Controller.Setup
end BlockFlow.Impl.Finite.Outer.StageWords
