import Engine.RationalReplayUpdatePlan

/-! # Composed physical region for a complete rounded update

The checked delta, aligned arithmetic, and endpoint scan regions
are placed inside retained frames. The intervening record packing
and final integer-grid rounding are finite compiled list passes.
-/

namespace Engine.RationalWords.ReplayUpdate

open MachineKit.Control

noncomputable def deltaCoreTree : InvariantProgram deltaCore.kernel :=
  .thenDo (.infer _) (.cached ReplayDelta.code ReplayDelta.tree)

noncomputable def deltaTree : InvariantProgram deltaPlan.kernel :=
  .thenDo (.infer _) (deltaCoreTree.first DeltaSaved)

noncomputable def zipCoreTree : InvariantProgram zipCore.kernel :=
  .cached ZipFold.code ZipFold.tree

noncomputable def baseTree : InvariantProgram basePlan.kernel :=
  .thenDo (.infer _) (zipCoreTree.first BaseSaved)

noncomputable def packTree : InvariantProgram packPlan.kernel := .infer _

noncomputable def endpointCoreTree : InvariantProgram endpointCore.kernel :=
  .cached EndpointFold.code EndpointFold.tree

noncomputable def endpointTree : InvariantProgram endpointPlan.kernel :=
  .thenDo (.infer _) (endpointCoreTree.first EndpointSaved)

noncomputable def divTree : InvariantProgram divPlan.kernel :=
  .thenDo (.infer _) (zipCoreTree.first Nat)

noncomputable def floorTree : InvariantProgram floorPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.cached FloorFold.code FloorFold.tree)) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo deltaTree baseTree)
    packTree) endpointTree) divTree) floorTree

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- Compile all six retained stages as one region, sharing their
-- nested arithmetic code via the cached checked controllers.
noncomputable def code := compile_invariant_region(tree)

end Engine.RationalWords.ReplayUpdate
