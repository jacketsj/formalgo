import BlockFlow.Impl.Finite.StageWords.Data
import BlockFlow.Impl.Finite.ReadoutWords.PhysicalData

/-! Exact bridge from the physical refinement readout to the
flat persistent point representation consumed by the stage
controller. Both newly materialized arrays are the entire
original-numbered primal and signed price tables. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine Engine.Library Engine.FixedGrid BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Ipm.Saddle

variable {n m J L K : ℕ} {V : Type}

/-- Exact physical readout arrays equal the flat encoding of
the represented source point after its actual update. -/
-- Sketch: The two raw output lengths equal the original
-- numbered coordinate counts. Compare all three primal and
-- three price intervals using their exact indexed bridges.
theorem readout_encode (x : IpmIn V n m J L K) (p : PointData n m J)
    (hi : ∀ u e,e∈x.inc u ↔ x.tail e=u ∨ x.head e=u)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts) :
    ReadoutWords.output (ReadoutWords.sourceInput x p S N α h r v)=
      encodePoint (updatePlan p x S N α h r v).value := by
  rw [ReadoutWords.source_output]
  let z := sparseUpdateWords x p S N α h r v
  let q := (updatePlan p x S N α h r v).value
  obtain ⟨hpr,hpy⟩ := sparseUpdateWords_entry x p hi S N α h r v
  have hl : z.1.length=m+(m+J) := by
    change (PrimalWords.output (primalWordsInput p N h r)).length=_
    rw [PrimalWords.output_length]
    simp [primalWordsInput]
  have hm : z.2.length=n+(m+J) := by
    change (FinishPrices.output (sparsePriceWordsInput x p S N (α*h) v)).length=_
    rw [FinishPrices.output_length]
    simp [sparsePriceWordsInput,finishWordsInput]
  change z=encodePoint q
  apply Prod.ext
  · apply Coordinates.ext hl (by simp [encodePoint])
    funext i
    have hq (i : Fin (m+(m+J))) :
        Coordinates.read (encodePoint q).1 i.val=primalRead q i := by
      simp [encodePoint,Coordinates.read,i.isLt]
    change Coordinates.read z.1 i.val=Coordinates.read (encodePoint q).1 i.val
    rw [hq]
    refine Fin.addCases ?_ ?_ i
    · intro e
      simpa only [primalKey,primalRead,l3a_cFlow,Fin.addCases_left,PointData.primalNum] using hpr (.inl e)
    · intro e
      refine Fin.addCases ?_ ?_ e
      · intro j
        simpa only [primalKey,primalRead,l3a_cSlack,Fin.addCases_right,Fin.addCases_left,PointData.primalNum]
          using hpr (.inr (.inl j))
      · intro j
        simpa only [primalKey,primalRead,l3a_cLoad,Fin.addCases_right,PointData.primalNum]
          using hpr (.inr (.inr j))
  · apply Coordinates.ext hm (by simp [encodePoint])
    funext i
    have hq (i : Fin (n+(m+J))) :
        Coordinates.read (encodePoint q).2 i.val=priceRead q i := by
      simp [encodePoint,Coordinates.read,i.isLt]
    change Coordinates.read z.2 i.val=Coordinates.read (encodePoint q).2 i.val
    rw [hq]
    refine Fin.addCases ?_ ?_ i
    · intro u
      exact hpy (.inl u)
    · intro e
      refine Fin.addCases ?_ ?_ e
      · intro j
        exact hpy (.inr (.inl j))
      · intro j
        exact hpy (.inr (.inr j))

end BlockFlow.Impl.Finite.Outer.StageWords
