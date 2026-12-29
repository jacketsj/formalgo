import BlockFlow.Impl.BuildWords.RecordPrefixBounds
import BlockFlow.Impl.BuildWords.CoefficientBatchRep
import BlockFlow.Impl.BuildWords.RecordBatchRep

/-! One public exponent dominates the proven scalar service bounds
of every phase of the sparse physical builder. It is linear in the
source width and the logarithm of sparse capacity, with a fixed
constant from the coefficient register tape. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine.RationalWords

def requiredBits (W V : Nat) : Nat :=
  max (10*W+6)
    (max (CutNumeratorBatch.resultWidth W V)
      (max (CutWidthBatch.resultWidth W V)
        (max (Registers.width (ColumnBatch.inputWidth W V) 3)
          (max (Registers.width (RecordBatch.inputWidth W V) 2)
            (max (CoefficientTape.tapeWidth (4*W+1)) (RecordStorage.prefixWidth W V))))))

structure SufficientCap (W V C : Nat) : Prop where
  residual : 2^(10*W+6)≤C
  numerator : 2^(CutNumeratorBatch.resultWidth W V)≤C
  mass : 2^(CutWidthBatch.resultWidth W V)≤C
  columns : 2^(Registers.width (ColumnBatch.inputWidth W V) 3)≤C
  records : 2^(Registers.width (RecordBatch.inputWidth W V) 2)≤C
  coefficients : 2^(CoefficientTape.tapeWidth (4*W+1))≤C
  prefixes : 2^(RecordStorage.prefixWidth W V)≤C

theorem sufficientCap {W V C : Nat} (h : 2^(requiredBits W V)≤C) :
    SufficientCap W V C := by
  constructor <;> apply Nat.le_trans _ h <;> apply Nat.pow_le_pow_right (by decide) <;>
    simp [requiredBits]

end BlockFlow.Impl.BuildWords.BuilderFrame
