import BlockFlow.Impl.Finite.ReadoutWords.PhysicalWork
import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.SourceWork

/-! The complete physical readout's charged region work on a
represented point. All sparse work is linear in the actual
degree-weighted cut volume up to the public key width. Old
primal, price and load quotient arrays contribute fixed passes. -/

namespace BlockFlow.Impl.Finite.Outer.ReadoutWords
open Engine Engine.FixedGrid Engine.Library.FlatRuns BlockFlow.Impl BlockFlow.Impl.Settings

variable {n m J L K : ℕ} {V : Type}

private theorem source_combination (E A C V n m J L W : ℕ)
    (hE : E≤(30*W+128)*V+16*L+72*W+237) (hA : A≤V) (hC : C≤2*V) :
    E+4*A+4*C+4*L+n+m+3*J+3*(n+(m+J))+3*(m+(m+J))+52≤
      (30*W+140)*V+20*L+4*n+10*m+9*J+72*W+289 := by
  calc
    _ ≤ ((30*W+128)*V+16*L+72*W+237)+4*V+4*(2*V)+4*L+n+m+3*J+
      3*(n+(m+J))+3*(m+(m+J))+52 := by gcongr
    _ = _ := by ring

/-- Complete actual sparse readout, with every coordinate array
and cut aggregation charged. The dimension width controls the
radix passes in the event construction. -/
-- Sketch: Substitute actual raw array lengths, then use the
-- source-specific sparse event and candidate volume bounds.
theorem source_work_le (x : IpmIn V n m J L K) (p : PointData n m J)
    (hi : ∀ u e,e∈x.inc u ↔ x.tail e=u ∨ x.head e=u)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts)
    (W : ℕ) (hn : n≤2^W) (hm : m≤2^W) (hL : L≤2^W) :
    work (sourceInput x p S N α h r v)≤
      (30*W+140)*Point.volume x+20*L+4*n+10*m+9*J+72*W+289 := by
  have hE := CutEventsWords.source_work_le x hi W hn hm hL
  have hA := CutEventsWords.member_volume_source x
  have hC := CutEventsWords.candidate_volume_source x hi
  have he : CutEventsWords.cutCount (CutEventsWords.sourceInput x)=L := by
    rw [CutEventsWords.sourceInput_rep]
    simp [CutEventsWords.pack,CutEventsWords.cutCount,CutEventsWords.sourceMembers]
  unfold work sourceInput
  simp only [events,loadDenoms,oldPrices,primal,primalWordsInput,List.length_ofFn,he]
  change _ + _ + _ + 4*L+n+m+3*J+3*(n+(m+J))+3*(m+(m+J))+52≤_
  exact source_combination _ _ _ _ _ _ _ _ _ hE hA hC

end BlockFlow.Impl.Finite.Outer.ReadoutWords
