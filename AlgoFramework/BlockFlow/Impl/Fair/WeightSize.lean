import BlockFlow.Impl.Fair.WeightSolveExact
import BlockFlow.Impl.Fair.ResponseSize
import BlockFlow.Impl.Fair.UpdateSize

/-! Physical size of both incidence directions, including retained inverse scales. -/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m L d l v r B : ℕ} (j : Job n m L)

def segments (a : Fin n → List (Fin m)) : PotentialWords.Transpose :=
  ((SegmentSums.data a).2,n,List.ofFn (SegmentSums.entry a))

theorem segments_length (a : Fin n → List (Fin m)) :
    (Code.encode (Value := Nat) (segments a)).length = SegmentSums.count a + 2*n + 3 := by
  change (Code.encode (Value := Nat) (SegmentSums.data a).2 ++
    ([n] ++ Code.encode (Value := Nat) (List.ofFn (SegmentSums.entry a)))).length = _
  rw [List.length_append,List.length_append,WordMetric.listLength _ (k := 1) (fun _ => rfl),
    WordMetric.listLength _ (k := 2) (fun _ => rfl),SegmentSums.payload,List.length_ofFn]
  simp only [List.length_cons,List.length_nil]
  omega

theorem segments_fit (a : Fin n → List (Fin m))
    (hn : n ≤ B) (hm : m ≤ B) (hv : SegmentSums.count a ≤ B) :
    WordMetric.Fits B (segments a) := by
  have h := (SegmentSums.payload a).le.trans hv
  refine WordMetric.prod (WordMetric.list h (fun _ hi =>
    WordMetric.nat ((SegmentSums.key_bound hi).le.trans hm)))
    (WordMetric.prod (WordMetric.nat hn) (WordMetric.ofFn hn ?_))
  intro i
  have ht := (SegmentSums.range_le a i).trans h
  exact WordMetric.prod (WordMetric.nat ((Nat.le_add_right _ _).trans ht))
    (WordMetric.nat ((Nat.le_add_left _ _).trans ht))

theorem code_length (k : ℕ) :
    (Code.encode (Value := Nat) (k,layout j)).length =
      10*m+5*n+5*L+Buckets.size j.transpose+j.rows.vertexSize+18 := by
  change ([k] ++ ((Code.encode (Value := Nat)
    (ResponseWords.params j.graph j.box j.demand j.D j.w j.W) ++
      Code.encode (Value := Nat) (segments (PotentialWords.memberships j.transpose))) ++
    ((Code.encode (Value := Nat) (segments (UpdateWords.members j.rows)) ++
       Code.encode (Value := Nat) (encode j.rate)) ++
        Code.encode (Value := Nat) (List.ofFn (encode ∘ j.inv))))).length = _
  simp only [List.length_append,List.length_cons,List.length_nil,ResponseWords.static_length,
    segments_length,PotentialWords.count_eq,UpdateWords.count_eq]
  rw [WordMetric.listLength (List.ofFn (encode ∘ j.inv)) (k := 3) (fun _ => rfl),List.length_ofFn]
  have : (Code.encode (Value := Nat) (encode j.rate)).length = 3 := rfl
  omega

-- Sketch: Charge each physical copy at its actual column length.
-- The zero-length selection mask still consumes its list header.
theorem copy_price :
    copyPrice (layout j) =
      7*(2*m+2*n+2*L+Buckets.size j.transpose+j.rows.vertexSize)+6*L+72 := by
  unfold copyPrice layout ResponseWords.params RouteWords.params
  simp only [ClonePlan.work_prod,ClonePlan.work_nat,ClonePlan.work_list,
    CMGPrep.EndpointCells.graphEdges,List.length_ofFn,List.length_nil,SegmentSums.payload,
    PotentialWords.count_eq,UpdateWords.count_eq,rowCount]
  omega

variable {j} (h : Valid j d l v r B)
include h

theorem metric {k : ℕ} (hk : k ≤ 2 ^ l) (hL : L ≤ 2 ^ j.W)
    (hs : Buckets.size j.transpose ≤ 2 ^ j.W) (hf : j.rows.vertexSize ≤ 2 ^ j.W) :
    inputMetric (k,layout j) ≤ 2 ^ (j.W+6) := by
  have hl : 2 ^ l ≤ 2 ^ j.W := by
    have hw := h.residual
    unfold Trace.errBits at hw
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn := h.vertices.trans hl
  have hm := h.edges.trans hl
  have hu := h.scalar.trans h.width
  have hv := ResponseWords.static_fits j.graph j.box j.demand h.box h.demand
    h.grid hn h.edges h.residual
  have hp := segments_fit (PotentialWords.memberships j.transpose) hn hL
    (by rw [PotentialWords.count_eq]; exact hs)
  have hr := segments_fit (UpdateWords.members j.rows) hL hn
    (by rw [UpdateWords.count_eq]; exact hf)
  have hi : WordMetric.Fits (2^j.W) (k,layout j) :=
    WordMetric.prod (WordMetric.nat (hk.trans hl)) (WordMetric.prod (WordMetric.prod hv hp)
      (WordMetric.prod (WordMetric.prod hr
        (WordMetric.ratio (width_fits (h.rate.mono hu)) le_rfl))
        (WordMetric.ofFn hL (fun i =>
          WordMetric.ratio (width_fits ((h.inverse i).mono hu)) le_rfl))))
  apply WordMetric.metric_le
  · exact fun a ha => (hi a ha).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [code_length,pow_add]
    have := Nat.one_le_pow j.W 2 (by decide)
    omega

end BlockFlow.Impl.Fair.WeightLoop.Solve
