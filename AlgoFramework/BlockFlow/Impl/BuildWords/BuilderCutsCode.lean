import BlockFlow.Impl.BuildWords.BuilderCuts
import MachineKit.Retain

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- The retained raw frame and sparse cut tables have nested layouts.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def retainedNumeratorTree : InvariantProgram numeratorPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain CutNumeratorBatch.code CutNumeratorBatch.tree NumSaved)) (.infer _)
noncomputable def retainedCrossingTree : InvariantProgram crossingPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain CutCrossingWord.code CutCrossingWord.tree Input)) (.infer _)
noncomputable def retainedWidthTree : InvariantProgram widthPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain CutWidthBatch.code CutWidthBatch.tree Input)) (.infer _)

set_option maxHeartbeats 24000000 in
-- Isolate the numerator region before retaining its frame.
noncomputable def numeratorCode := compile_invariant_region(retainedNumeratorTree)
noncomputable def numeratorCached : InvariantProgram numeratorPlan.kernel :=
  .cached numeratorCode retainedNumeratorTree
set_option maxHeartbeats 24000000 in
-- Reuse the checked sparse crossing region.
noncomputable def crossingCode := compile_invariant_region(retainedCrossingTree)
noncomputable def crossingCached : InvariantProgram crossingPlan.kernel :=
  .cached crossingCode retainedCrossingTree
set_option maxHeartbeats 16000000 in
-- Reuse the checked guarded segment sum.
noncomputable def widthCode := compile_invariant_region(retainedWidthTree)
noncomputable def widthCached : InvariantProgram widthPlan.kernel := .cached widthCode retainedWidthTree

noncomputable def cutCachedTree : InvariantProgram cutPlan.kernel :=
  .thenDo (.thenDo (.thenDo numeratorCached (InvariantProgram.retain crossingCode retainedCrossingTree (Residual × Nat × List Words)))
    (InvariantProgram.retain widthCode retainedWidthTree (Residual × Nat × List Words))) (.infer _)

set_option maxHeartbeats 16000000 in
-- Only the product rearrangement between retained cut stages is new.
noncomputable def cutCode := compile_invariant_region(cutCachedTree)
noncomputable def cutCached : InvariantProgram cutPlan.kernel := .cached cutCode cutCachedTree

end BlockFlow.Impl.BuildWords.BuilderFrame
