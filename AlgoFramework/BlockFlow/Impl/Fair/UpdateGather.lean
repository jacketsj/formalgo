import BlockFlow.Impl.Fair.UpdatePlan
import Engine.RationalSegmentSumsWord
import MachineKit.MobileFirst

/-! Retain the old signs and rate throughout the sparse error scan. -/

namespace BlockFlow.Impl.Fair.UpdateWords

open MachineKit.Control Engine.RationalWords

noncomputable def gatherTree : InvariantProgram (SegmentSums.plan.first Static).kernel :=
  SegmentSums.tree.first Static

noncomputable def gatherCode := SegmentSums.code.first Static

noncomputable def cachedGather : InvariantProgram (SegmentSums.plan.first Static).kernel :=
  .cached gatherCode gatherTree

end BlockFlow.Impl.Fair.UpdateWords
