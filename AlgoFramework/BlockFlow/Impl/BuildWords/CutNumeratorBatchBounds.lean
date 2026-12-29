import BlockFlow.Impl.BuildWords.CutNumeratorBatchRep

/-! The exact composed numerator cost is linear in the actual original
incidence and cut-member volumes, times the guarded rational fee. -/

namespace BlockFlow.Impl.BuildWords.CutNumeratorBatch
open Engine Engine.RationalWords

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ) (C : Nat)

theorem work_pack :
    work (pack x bal cap C) =
      8*(n+m)+8*L+40+
        (VertexNumerator.volume x+SegmentSums.count x.cuts)*(Guard.work (C,0,zero,zero)+4)+
        (n+m+L)*(Guard.work (C,0,zero,zero)+8) := by
  unfold work extra pack
  rw [VertexNumerator.work_pack]
  have hc : VertexNumerator.count (VertexNumerator.pack x bal cap C) = n+m :=
    VertexNumerator.prepare_count x bal cap C
  have hlen : (SegmentSums.data x.cuts).1.length = L := by
    simp [SegmentSums.data,SegmentSums.keys]
  have hv : SegmentCSR.volume (SegmentSums.data x.cuts) = SegmentSums.count x.cuts := by
    rw [SegmentSums.data,SegmentCSR.volume_encode,← SegmentSums.data,SegmentSums.payload]
  change 4*(n+m)+10+
    VertexNumerator.volume x*(Guard.work (C,0,zero,zero)+4)+(n+m)*(Guard.work (C,0,zero,zero)+8)+
    (4*VertexNumerator.count (VertexNumerator.pack x bal cap C)+8*(SegmentSums.data x.cuts).1.length+30+
      SegmentCSR.volume (SegmentSums.data x.cuts)*(Guard.work (C,0,zero,zero)+4)+
      (SegmentSums.data x.cuts).1.length*(Guard.work (C,0,zero,zero)+8)) = _
  rw [hc,hlen,hv]
  ring

end BlockFlow.Impl.BuildWords.CutNumeratorBatch
