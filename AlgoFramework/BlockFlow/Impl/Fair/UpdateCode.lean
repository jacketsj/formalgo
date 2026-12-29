import BlockFlow.Impl.Fair.UpdateGather
import BlockFlow.Impl.Fair.UpdateTransfer

/-! Compose checked mobile regions while retaining the signed row data. -/

namespace BlockFlow.Impl.Fair.UpdateWords
open MachineKit.Control Engine.RationalWords

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo cachedGather cachedPass)
    (.thenDo (.infer _) UpdateRows.cachedTree)

-- The two nested controllers are shared through their checked regions.
set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.Fair.UpdateWords
