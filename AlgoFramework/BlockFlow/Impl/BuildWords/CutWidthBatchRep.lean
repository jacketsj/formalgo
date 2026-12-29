import BlockFlow.Impl.BuildWords.CutWidthBatch
import BlockFlow.Impl.BuildWords.CutCrossingRep
import BlockFlow.Impl.BuildRat.SweepWidthTrace

/-! The physical width words are the original cut scan's exact first
accumulator. Each oriented tag selects the same primal value as its
half-edge. Common primal denominators control all intermediate sums. -/

namespace BlockFlow.Impl.BuildWords.CutWidthBatch
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)

def halfValues : List Words := List.ofFn (fun e : Fin (m+m) => encode (CutEvents.halfValue x e))

def pack (C : Nat) : Input :=
  (C,halfValues x,Segments.encode (CutCrossingRep.crossingTags x))

def value (t : Fin (HalfIncidence.tags m)) : ℚ :=
  if ht : t.val/2 < m+m then CutEvents.halfValue x ⟨t.val/2,ht⟩ else 0

def tag (e : CutEvents.Event n m) : Fin (HalfIncidence.tags m) :=
  ⟨HalfIncidence.tag e,HalfIncidence.tag_bound e⟩

def rows (k : Fin L) : List (Fin (HalfIncidence.tags m)) :=
  (CutCrossingRep.crossingEvents x k).map tag

private theorem value_tag (e : CutEvents.Event n m) : value x (tag e) = CutEvents.halfValue x e.1 := by
  have hb : (if e.2.1 then 1 else 0 : Nat)<2 := by cases e.2.1 <;> decide
  have he : (tag e).val/2=e.1.val := by
    unfold tag HalfIncidence.tag
    rw [Nat.mul_add_div (by decide : 0<2),Nat.div_eq_of_lt hb,Nat.add_zero]
  unfold value
  rw [dif_pos (by rw [he]; exact e.1.isLt)]
  congr 1
  exact Fin.ext he

theorem rows_mass (k : Fin L) :
    ((rows x k).map (value x)).sum = CutEvents.mass x (CutCrossingRep.crossingEvents x k) := by
  unfold rows CutEvents.mass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  exact value_tag x e

private theorem half_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) (e : Fin (m+m)) :
    RatWidth W (CutEvents.halfValue x e) := by
  unfold CutEvents.halfValue
  split
  · exact h.flow_width _
  · exact h.slack_width _

private theorem half_den {P D W : Nat} (h : BuildRat.SourceWidth x P D W) (e : Fin (m+m)) :
    Denom P (CutEvents.halfValue x e) := by
  unfold CutEvents.halfValue
  split
  · exact h.flow_den _
  · exact h.slack_den _

theorem value_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) (t : Fin (HalfIncidence.tags m)) :
    RatWidth W (value x t) := by
  unfold value
  split
  · exact half_width x h _
  · have hp : 1<2^W := (show 1≤x.alpha.den from x.alpha.den_pos).trans_lt h.alpha_width.2
    simpa [RatWidth] using hp

theorem value_den {P D W : Nat} (h : BuildRat.SourceWidth x P D W) (t : Fin (HalfIncidence.tags m)) :
    Denom P (value x t) := by
  unfold value
  split
  · exact half_den x h _
  · exact Denom.zero _

private theorem incident_length (u : Fin (n+m)) :
    (CutEvents.incident x u).length ≤ BuildRat.CutWidth.memberFee x u := by
  cases he : finSumFinEquiv.symm u with
  | inl v =>
    rw [CutEvents.incident,BuildRat.CutWidth.memberFee,he]
    have aux (es : List (Fin m)) :
        (es.flatMap (CutEvents.origRecord x v)).length ≤ 2*es.length := by
      induction es with
      | nil => simp
      | cons e es ih =>
        have h : (CutEvents.origRecord x v e).length ≤ 2 := by
          unfold CutEvents.origRecord
          split <;> split <;> simp
        simp only [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    change ((x.inc v).flatMap (CutEvents.origRecord x v)).length ≤ 1+3*(x.inc v).length
    exact (aux (x.inc v)).trans (by omega)
  | inr e => simp [CutEvents.incident,BuildRat.CutWidth.memberFee,he,CutEvents.midpointRecords]

theorem rows_length {V : Nat} (hcap : Build.capacity x ≤ 2^V) (k : Fin L) :
    (rows x k).length ≤ 2^V := by
  have hraw (us : List (Fin (n+m))) :
      (us.flatMap (CutEvents.incident x)).length ≤ BuildRat.CutWidth.fee x us := by
    induction us with
    | nil => simp [BuildRat.CutWidth.fee]
    | cons u us ih =>
      have hu := incident_length x u
      simp only [List.flatMap_cons,List.length_append,BuildRat.CutWidth.fee,List.map_cons,List.sum_cons] at *
      omega
  change ((CutEvents.active (Build.member x k) ((x.cuts k).flatMap (CutEvents.incident x))).map tag).length ≤ _
  rw [List.length_map]
  exact ((List.length_filter_le _ _).trans (hraw (x.cuts k))).trans
    ((BuildRat.cutFee_le_capacity x k).trans hcap)

def resultWidth (W V : Nat) : Nat := 2*W+V+1

theorem safe {P D W V C : Nat} (h : BuildRat.SourceWidth x P D W) (hcap : Build.capacity x ≤ 2^V)
    (hc : 2^(resultWidth W V) ≤ C) : SegmentSums.Safe (rows x) (value x) C := by
  have hW : 2^W ≤ C := (Nat.pow_le_pow_right (by decide) (by unfold resultWidth; omega)).trans hc
  refine ⟨(fun t => Guard.within_of_fits (width_fits (value_width x h t)) hW),?_⟩
  intro k i
  have hlen : (((rows x k).take i).map (value x)).length ≤ 2^V := by
    simp only [List.length_map,List.length_take]
    exact (min_le_right _ _).trans (rows_length x hcap k)
  have hw := list_sum_width h.grid_pos h.grid_le hlen (u := W)
    (fun q hq => by obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq; exact value_den x h t)
    (fun q hq => by obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq; exact (value_width x h t).abs_le)
  exact Guard.within_of_fits (width_fits (hw.mono (show W+(V+W)+1≤resultWidth W V by
    unfold resultWidth; omega))) hc

theorem data_rows : SegmentSums.data (rows x) = Segments.encode (CutCrossingRep.crossingTags x) := by
  unfold SegmentSums.data SegmentSums.keys CutCrossingRep.crossingTags rows
  simp [List.map_map,Function.comp_def,tag]

theorem prepare_pack (C : Nat) : prepare (pack x C) = SegmentCSR.pack (rows x) (value x) C := by
  unfold prepare SegmentCSR.pack pack
  rw [data_rows]
  congr 1
  have he : values (C,halfValues x,Segments.encode (CutCrossingRep.crossingTags x)) = SegmentSums.values (value x) := by
    unfold values SegmentSums.values
    have hcount : tags (C,halfValues x,Segments.encode (CutCrossingRep.crossingTags x)) = HalfIncidence.tags m := by
      simp [tags,halfValues,HalfIncidence.tags]
      omega
    rw [hcount]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let t : Fin (HalfIncidence.tags m) := ⟨i,by simpa using hj⟩
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      change ((halfValues x)[i/2]?).getD zero = encode (value x t)
      unfold value
      by_cases ht : i/2 < m+m
      · rw [dif_pos ht]
        simp [halfValues,ht,t]
      · rw [dif_neg ht]
        simp [halfValues,ht,show zero=encode 0 from rfl]
  rw [he]

/-- One physical segmented pass returns the exact source width for
each cut and keeps its oriented crossing table available. -/
theorem output_exact {P D W V C : Nat} (h : BuildRat.SourceWidth x P D W) (hcap : Build.capacity x ≤ 2^V)
    (hc : 2^(resultWidth W V) ≤ C) :
    output (pack x C) = (Segments.encode (CutCrossingRep.crossingTags x),1,
      List.ofFn (fun k : Fin L => encode (CutEvents.mass x (CutCrossingRep.crossingEvents x k)))) := by
  have he := SegmentCSR.output_exact (safe x h hcap hc)
  unfold output finish summed
  rw [prepare_pack]
  change (SegmentSums.data (rows x),AccTable.output (SegmentCSR.output (SegmentCSR.pack (rows x) (value x) C)).2) = _
  rw [he,AccTable.output_ofFn,data_rows]
  congr 2
  apply congrArg List.ofFn
  funext k
  rw [rows_mass]

end BlockFlow.Impl.BuildWords.CutWidthBatch
