import BlockFlow.Impl.BuildWords.CutNumeratorBatchCost

/-! Exact physical numerator words under the public source and length
bounds. Neither the membership marks nor saddle-system validity enter
the proof. Each cut list is consumed with all its original repetitions. -/

namespace BlockFlow.Impl.BuildWords.CutNumeratorBatch
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ)

def pack (C : Nat) : Input := (VertexNumerator.pack x bal cap C,SegmentSums.data x.cuts)

def resultWidth (W V : Nat) : Nat := 2*W+V+VertexNumerator.resultWidth W+1

theorem safe {P D W V C : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (hi : ∀ v, (x.inc v).length ≤ 2^W)
    (hl : ∀ k, (x.cuts k).length ≤ 2^V) (hc : 2^(resultWidth W V) ≤ C) :
    SegmentSums.Safe x.cuts (CutNumerator.vertex x bal cap) C := by
  have hCD : 2^(VertexNumerator.resultWidth W) ≤ C :=
    (Nat.pow_le_pow_right (by decide) (by unfold resultWidth; omega)).trans hc
  have hwidth := VertexNumerator.vertex_width x bal cap h hr hi
  refine ⟨(fun u => Guard.within_of_fits (width_fits (hwidth u)) hCD),?_⟩
  intro j i
  have hD : P*D ≤ 2^(W+W) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul h.grid_le h.demand_le
  have hsize : ((x.cuts j).take i).length ≤ 2^V :=
    (by simpa only [List.length_take] using (min_le_right i (x.cuts j).length).trans (hl j))
  have hpre := list_sum_width (Nat.mul_pos h.grid_pos h.demand_pos) hD
    (xs := ((x.cuts j).take i).map (CutNumerator.vertex x bal cap)) (v := V)
    (by simpa using hsize) (u := VertexNumerator.resultWidth W)
    (fun q hq => by obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq; exact VertexNumerator.vertex_den x bal cap h hr u)
    (fun q hq => by obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq; exact (hwidth u).abs_le)
  exact Guard.within_of_fits (width_fits (hpre.mono (show W+W+(V+VertexNumerator.resultWidth W)+1 ≤
    resultWidth W V by unfold resultWidth; omega))) hc

/-- Return exactly the original scan's numerator for every stored cut,
along with the unchanged membership CSR and successful flag. -/
theorem output_exact {P D W V C : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (hi : ∀ v, (x.inc v).length ≤ 2^W)
    (hl : ∀ k, (x.cuts k).length ≤ 2^V) (hc : 2^(resultWidth W V) ≤ C) :
    output (pack x bal cap C) =
      (SegmentSums.data x.cuts,1,List.ofFn (fun k : Fin L => encode (CutNumerator.numerator x bal cap (x.cuts k)))) := by
  let f := CutNumerator.vertex x bal cap
  have hCD : 2^(VertexNumerator.resultWidth W) ≤ C :=
    (Nat.pow_le_pow_right (by decide) (by unfold resultWidth; omega)).trans hc
  have hvertex := VertexNumerator.output_exact x bal cap h hr hi hCD
  have hvalues := AccTable.output_ofFn (fun u => encode (f u))
  have hsum := SegmentCSR.output_exact (safe x bal cap h hr hi hl hc)
  unfold output firstStage valueStage sumStage sumPrepare finishStage
  change (let z := SegmentCSR.output (C,(AccTable.output (VertexNumerator.output (VertexNumerator.pack x bal cap C))).2,
      SegmentSums.data x.cuts)
    let c := AccTable.output z.2
    (z.1.2.2,min c.1 (AccTable.output (VertexNumerator.output (VertexNumerator.pack x bal cap C))).1,c.2)) = _
  rw [hvertex]
  change (let z := SegmentCSR.output (C,(AccTable.output (List.ofFn (fun u => (1,encode (f u))))).2,
      SegmentSums.data x.cuts)
    let c := AccTable.output z.2
    (z.1.2.2,min c.1 (AccTable.output (List.ofFn (fun u => (1,encode (f u))))).1,c.2)) = _
  rw [hvalues]
  change (SegmentSums.data x.cuts,min (AccTable.output (SegmentCSR.output (SegmentCSR.pack x.cuts f C)).2).1 1,
    (AccTable.output (SegmentCSR.output (SegmentCSR.pack x.cuts f C)).2).2) = _
  rw [hsum,AccTable.output_ofFn]
  rfl

end BlockFlow.Impl.BuildWords.CutNumeratorBatch
