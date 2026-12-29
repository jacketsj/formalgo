import BlockFlow.Impl.Fair.PairWords.SparsePublicPrice
import BlockFlow.Impl.Fair.PairWords.Schedule
import BlockFlow.Impl.Fair.ProviderData
import BlockFlow.Impl.Level.EnvelopeMetric

/-! Public coefficient for the retained physical fair pair on a
represented compact parent. The sparse bound follows from the
actual local rows and overlap, including on unsuccessful replies. -/
namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.Fair.PairWords

def physicalPairUnit (H : Nat) := 20*(H+1)*Packed.fairUnit (4*(H+1))

private theorem span_le {n m L V E k j H R : Nat}
    (hn : n=k+3) (hm : m=j+(k+(k+k))) (hR : R≤H)
    (hL : L≤(R+1)*n) (hV : V≤(R+1)*n) (hE : E≤2*(R+1)*m) :
    SparseArithmetic.span n m L V E ≤20*(H+1)*(k+j+1) := by
  have hx : n+m+1≤4*(k+j+1) := by omega
  have hy : SparseArithmetic.span n m L V E ≤ (2*(H+1)+1)*(n+m+1) := by
    unfold SparseArithmetic.span
    have h₁ := Nat.mul_le_mul_right n (Nat.add_le_add_right hR 1)
    have h₂ := Nat.mul_le_mul_right m (show 2*(R+1)≤2*(H+1) by omega)
    nlinarith
  calc
    _ ≤ (2*(H+1)+1)*(4*(k+j+1)) := hy.trans (Nat.mul_le_mul_left _ hx)
    _ ≤ _ := by nlinarith

variable {n m a k j L B r q : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k j} {d : PackedGraph.Data ℚ n m a k j}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

-- Both public counts and the complete physical arithmetic width
-- are bounded by the common public hierarchy exponent.
theorem packed_fair_work (hrep : Rep pack d P c cuts L)
    (hk : k≤B) (hj : j≤B) (hL : L≤levelCountBound B)
    (x : Schedule.Request (k+3) (j+(k+(k+k))) d.rowCount)
    (hr : x.rows=packedRowData d)
    (h : Schedule.Bounds x (publicCounts B r) (fairInputBits B r q) (fairOverlap B)
      (ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) (publicCounts B r))) :
    Retained.work (Retained.input (x.data (publicCounts B r) (fairInputBits B r q)
      (ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) (publicCounts B r)))) ≤
      physicalPairUnit (hierarchyWidthPolynomial B r q)*(k+j+1) := by
  let H := hierarchyWidthPolynomial B r q
  let b := beforeFairBits B r q
  let v := fairInputBits B r q
  let S := publicCounts B r
  let W := ScheduleFormula.fairWidth v (fairOverlap B) S
  have hf : ((S.outer≤H ∧ S.residual≤H ∧ S.correction≤H) ∧
      logCount B≤H ∧ roundBound B r≤H ∧ depthBound B r≤H ∧ fairOverlap B≤H ∧
      b≤H ∧ v≤H) ∧ Trace.fairMassBits v S≤H ∧ publicFairBits B r q≤H ∧ W≤H ∧
      publicFairOutputBits B r q≤H ∧ publicNodeBits B r q≤H ∧ H≤H := by
    simpa only [EnvelopeWords.source,Counts.encode,WordMetric.prod_iff,WordMetric.nat_iff] using
      EnvelopeCaps.source_fits B r q
  have hrow := hrep.family.overlap.length_le hrep.family.nonempty
  rw [d.cuts_length] at hrow
  have hdims := publicAuxDims_le (B := B) (r := r) (q := q) hk hj
  have hLb : L+1≤b := by unfold b beforeFairBits publicConstantBits; omega
  have hp : d.rowCount≤2^H := by
    have hprod := bits_mul_le (hLb.trans Nat.lt_two_pow_self.le) hdims.1
    have hv : b+b≤v := by unfold v b fairInputBits; omega
    exact hrow.trans (hprod.trans (Nat.pow_le_pow_right (by decide) (hv.trans hf.1.2.2.2.2.2.2)))
  have hwork := Retained.sparse_work h.valid hf.2.2.2.1 hf.1.1.1 hf.1.1.2.1 hf.1.1.2.2 hp
  have hV := (packedRowData_rep hrep).vertexSize_le hrep.family.overlap
  have hE := (packedRowData_rep hrep).edgeSize_le hrep.family.overlap
  rw [← hr] at hV hE
  have hs := span_le (H := H) (R := L) rfl rfl
      ((show L≤b by omega).trans hf.1.2.2.2.2.2.1) hrow hV hE
  change _ ≤ physicalPairUnit H*(k+j+1)
  calc
    _ ≤ Packed.fairUnit (4*(H+1))*SparseArithmetic.span (k+3) (j+(k+(k+k))) d.rowCount
      x.rows.vertexSize x.rows.edgeSize := hwork
    _ ≤ Packed.fairUnit (4*(H+1))*(20*(H+1)*(k+j+1)) := Nat.mul_le_mul_left _ hs
    _ = _ := by unfold physicalPairUnit; ring

end BlockFlow.Impl.Level
