import BlockFlow.Impl.Fair.PotentialPlan

/-! Compose checked mobile regions while retaining the sparse transpose. -/

namespace BlockFlow.Impl.Fair.PotentialWords
open MachineKit.Control Engine.RationalWords

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (CoeffRows.cachedTree.first Transpose) (.infer _))
    (.thenDo (.infer _) SegmentSums.cachedTree)

-- The two nested controllers are shared through their checked regions.
set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.Fair.PotentialWords
