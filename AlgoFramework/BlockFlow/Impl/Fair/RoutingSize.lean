import BlockFlow.Impl.Fair.RoutingShadow
import BlockFlow.Impl.Fair.RoutingExact

/-! Size and word bounds for an extended routing family. -/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m L d l v r k : ℕ} (j : Data n m L)

theorem count_vs : SegmentSums.count j.vs = j.rows.vertexSize :=
  UpdateWords.count_eq _

theorem count_es : SegmentSums.count j.es = j.rows.edgeSize := by
  simp only [SegmentSums.count,j.address_length,List.sum_ofFn,RowData.edgeSize]

-- Sketch: Reorder the static fields and use the three separate
-- incidence lengths. The base capacities occupy one more column.
theorem input_length (k : ℕ) :
    (Code.encode (Value := Nat) (j.input k)).length =
      13*m+5*n+4*(L+1)+Buckets.size j.rows.members+j.rows.vertexSize+j.rows.edgeSize+21 := by
  have h := ResponseWords.static_length j.graph j.box j.demand j.D j.w j.W
  have he : (Code.encode (Value := Nat) (encode j.eta)).length = 3 := rfl
  have hk : (Code.encode (Value := Nat) k).length = 1 := rfl
  have hc := WordMetric.listLength (List.ofFn (encode ∘ j.base)) (k := 3) (fun _ => rfl)
  rw [List.length_ofFn] at hc
  simp only [ResponseWords.params,RouteWords.params,pairLength] at h
  simp only [Data.input,Data.frame,Data.tables,pairLength,he,hk,hc,Solve.segments_length,
    PotentialWords.count_eq,count_vs,count_es]
  omega

namespace Bounds
variable {j} (h : Bounds j d l v r k)
include h

theorem metric (hL : L+1 ≤ 2^j.W) (ht : Buckets.size j.rows.members ≤ 2^j.W)
    (hf : j.rows.vertexSize ≤ 2^j.W) (ha : j.rows.edgeSize ≤ 2^j.W) :
    inputMetric (j.input k) ≤ 2^(j.W+6) := by
  have hw := h.param
  unfold Trace.paramBits Trace.inverseBits at hw
  have hl : 2^l ≤ 2^j.W := Nat.pow_le_pow_right (by decide) (by omega)
  have hn := h.vertices.trans hl
  have hm := h.edges.trans hl
  have hv := ResponseWords.static_fits j.graph j.box j.demand h.box h.demand h.grid hn
    h.edges h.valid.residual
  have hs := Solve.segments_fit (PotentialWords.memberships j.rows.members) hn hL
    (by rw [PotentialWords.count_eq]; exact ht)
  have hr := Solve.segments_fit j.vs hL hn (by rw [count_vs]; exact hf)
  have hm' : m+m ≤ 2^j.W := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ j.W by omega))
    rw [pow_succ,Nat.mul_two]
    exact Nat.add_le_add h.edges h.edges
  have hb := Solve.segments_fit j.es hL hm' (by rw [count_es]; exact ha)
  have he : WordMetric.Fits (2^j.W) (encode j.eta) :=
    WordMetric.ratio (width_fits (h.eta.mono (show v ≤ j.W by omega))) le_rfl
  have hc : WordMetric.Fits (2^j.W) (List.ofFn (encode ∘ j.base)) :=
    WordMetric.ofFn hm fun i => WordMetric.ratio
      (width_fits (((h.base i).width h.grid).mono (show d+j.w+1 ≤ j.W by omega))) le_rfl
  have hi : WordMetric.Fits (2^j.W) (j.input k) := by
    simp only [ResponseWords.params,RouteWords.params,WordMetric.prod_iff] at hv
    have hk := WordMetric.nat (h.rounds.trans hl)
    simp only [Data.input,Data.frame,Data.tables,WordMetric.prod_iff]
    tauto
  apply WordMetric.metric_le
  · exact fun i hi' => (hi i hi').trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [input_length,pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := j.W)
    omega

end Bounds

end BlockFlow.Impl.Fair.RoutingWords
