import BlockFlow.Impl.Fair.ResponsePlan
import BlockFlow.Impl.Fair.PotentialCode
import MachineKit.Retain

/-! Reuse the compiled routing region after the signed row computation. -/

namespace BlockFlow.Impl.Fair.ResponseWords

open Engine.RationalWords MachineKit.Control

noncomputable def startTree : InvariantProgram start.kernel :=
  .thenDo (InvariantProgram.retain PotentialWords.code PotentialWords.tree Static) (.infer _)

noncomputable def transferTree : InvariantProgram transfer.kernel :=
  .thenDo (AccTable.tree.first Static) (.infer _)

set_option maxHeartbeats 8000000 in
-- Compose the retained potential region with the trailing projection.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 16384 in
noncomputable def startCode := compile_invariant_region(startTree)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.cached startCode startTree) transferTree) (.cached Route.code Route.tree)

set_option maxHeartbeats 4000000 in
-- Both cached subprograms retain their original product layouts.
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.Fair.ResponseWords
