import BlockFlow.Impl.BuildWords.BuilderCaps

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine.RationalWords

/-- The public rational cap grows with an explicitly linear
exponent in the two source size parameters. -/
theorem requiredBits_le (W V : Nat) : requiredBits W V≤4096*(W+V+1) := by
  unfold requiredBits CutNumeratorBatch.resultWidth CutWidthBatch.resultWidth
    VertexNumerator.resultWidth Registers.width ColumnBatch.inputWidth RecordBatch.inputWidth
    CoefficientTape.tapeWidth RecordStorage.prefixWidth BuildRat.prefixColumnWidth
    BuildRat.sweepTraceWidth BuildRat.CutWidth.traceWidth
  simp only [CutNumeratorBatch.resultWidth,CutWidthBatch.resultWidth,VertexNumerator.resultWidth,Nat.reducePow]
  omega

end BlockFlow.Impl.BuildWords.BuilderFrame
