import BlockFlow.Impl.BuildWords.VertexNumeratorRep

/-! The shared physical split-vertex residual table returns the
source cut-numerator summand byte for byte in original/midpoint order. -/

namespace BlockFlow.Impl.BuildWords.VertexNumerator
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ)

theorem prepare_count (C : Nat) : (prepare (pack x bal cap C)).2.2.1 = n+m := by
  simp [prepare,pack,count,vertices]

private theorem header_orig (C : Nat) (v : Fin n) :
    RowBatch.header (prepare (pack x bal cap C)) v.val =
      (v.val,Segments.start (BalanceBatch.segments x) v.val,(x.inc v).length,encode (bal v)) := by
  have hlt : v.val < (BalanceBatch.keyRows x).length := by simp [BalanceBatch.keyRows,v.isLt]
  have hsize : Segments.size (BalanceBatch.segments x) v.val = (x.inc v).length := by
    rw [BalanceBatch.segments,Segments.size_encode hlt]
    simp [BalanceBatch.keyRows]
  have hv : v.val < n+m := by omega
  simp [RowBatch.header,prepare,pack,Coordinates.read,count,vertices,rowHeader,v.isLt,hsize,hv]

theorem header_mid (C : Nat) (e : Fin m) :
    RowBatch.header (prepare (pack x bal cap C)) (n+e.val) =
      (n+e.val,0,0,encode (cap e)) := by
  have hlt : n+e.val < n+m := by omega
  have hn : ¬n+e.val < n := by omega
  simp [RowBatch.header,prepare,pack,Coordinates.read,count,vertices,rowHeader,hlt,hn,e.isLt]

theorem orig_size (C : Nat) (v : Fin n) :
    size (view (prepare (pack x bal cap C)).2.1 (RowBatch.header (prepare (pack x bal cap C)) v.val)) =
      (x.inc v).length := by
  rw [header_orig x bal cap]
  have hlt : v.val < (BalanceBatch.keyRows x).length := by simp [BalanceBatch.keyRows,v.isLt]
  have hstop := Segments.stop_le_payload (xs := BalanceBatch.keyRows x) hlt
  have he := Segments.stop_eq_start_add (xs := BalanceBatch.keyRows x) hlt
  change Segments.stop (BalanceBatch.segments x) v.val ≤ (BalanceBatch.segments x).2.length at hstop
  change Segments.stop (BalanceBatch.segments x) v.val =
    Segments.start (BalanceBatch.segments x) v.val + _ at he
  have hrow : (BalanceBatch.keyRows x)[v.val] = (x.inc v).map Fin.val := by simp [BalanceBatch.keyRows]
  rw [hrow,List.length_map] at he
  change min (x.inc v).length ((BalanceBatch.segments x).2.length-Segments.start (BalanceBatch.segments x) v.val) = _
  exact min_eq_left (by omega)

private theorem orig_term (C : Nat) (v : Fin n) (i : Nat) (hi : i < (x.inc v).length) :
    term (view (prepare (pack x bal cap C)).2.1 (RowBatch.header (prepare (pack x bal cap C)) v.val)) i =
      if x.head (x.inc v)[i] = v then (2,encode (cap (x.inc v)[i])) else (1,zero) := by
  let e := (x.inc v)[i]
  have hlt : v.val < (BalanceBatch.keyRows x).length := by simp [BalanceBatch.keyRows,v.isLt]
  have hrow : (BalanceBatch.keyRows x)[v.val] = (x.inc v).map Fin.val := by simp [BalanceBatch.keyRows]
  have hg := Segments.get_encode (xs := BalanceBatch.keyRows x) hlt (j := i)
    (by rw [hrow,List.length_map]; exact hi)
  have hs : Segments.size (BalanceBatch.segments x) v.val = (x.inc v).length := by
    rw [BalanceBatch.segments,Segments.size_encode hlt,hrow,List.length_map]
  simp only [BalanceBatch.keyRows,List.getElem_ofFn,List.getElem_map] at hg
  change _ = e.val at hg
  change (if i < Segments.size (BalanceBatch.segments x) v.val then
    Coordinates.read (BalanceBatch.segments x).2 (Segments.start (BalanceBatch.segments x) v.val+i)
    else default) = e.val at hg
  rw [hs,if_pos hi] at hg
  rw [header_orig x bal cap]
  unfold term
  change (if (Coordinates.read (List.ofFn (fun e => ((x.head e).val,encode (cap e))))
    (Coordinates.read (BalanceBatch.segments x).2 (Segments.start (BalanceBatch.segments x) v.val+i))).1 = v.val
      then (2,(Coordinates.read (List.ofFn (fun e => ((x.head e).val,encode (cap e))))
        (Coordinates.read (BalanceBatch.segments x).2 (Segments.start (BalanceBatch.segments x) v.val+i))).2)
      else (1,zero)) = _
  rw [hg]
  have he : Coordinates.read (List.ofFn (fun e => ((x.head e).val,encode (cap e)))) e.val =
      ((x.head e).val,encode (cap e)) := by simp [Coordinates.read,e.isLt]
  rw [he]
  by_cases hv : x.head e=v
  · simp [hv,e]
  · have hne : (x.head e).val ≠ v.val := fun h => hv (Fin.ext h)
    change (if (x.head e).val = v.val then (2,encode (cap e)) else (1,zero)) =
      if x.head e=v then (2,encode (cap e)) else (1,zero)
    rw [if_neg hne,if_neg hv]

private theorem within_width {C W : Nat} {q : ℚ} (h : RatWidth W q) (hc : 2^W ≤ C) :
    Guard.within C (encode q) := Guard.within_of_fits (width_fits h) hc

theorem orig_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (v : Fin n) (hlen : (x.inc v).length ≤ 2^W)
    (hc : 2^(resultWidth W) ≤ C) :
    RowBatch.rowResult size term view post (prepare (pack x bal cap C)) v.val =
      (1,encode (bal v - CutNumerator.headSum x cap v)) := by
  let p := view (prepare (pack x bal cap C)).2.1 (RowBatch.header (prepare (pack x bal cap C)) v.val)
  let ref (i : Nat) := encode (prefixValue x cap v i)
  have hsmall : 2^(12*W+7) ≤ C :=
    (Nat.pow_le_pow_right (by decide) (by unfold resultWidth; omega)).trans hc
  have hs : size p = (x.inc v).length := orig_size x bal cap C v
  have ht (i : Nat) (hi : i < size p) : Guard.within C (term p i).2 := by
    have hi' : i < (x.inc v).length := by rw [← hs]; exact hi
    dsimp only [p]
    rw [orig_term x bal cap C v i hi']
    split
    · exact within_width (cap_width x bal cap h hr _) hsmall
    · exact Guard.zero_within _
  have hreply (i : Nat) (hi : i < size p) :
      Service.reply ((term p i).1,ref i,(term p i).2) = Service.scalar (ref (i+1)) := by
    have hi' : i < (x.inc v).length := by rw [← hs]; exact hi
    dsimp only [p,ref]
    rw [orig_term x bal cap C v i hi',partial_succ x cap v i hi']
    unfold signedTerm
    split
    · rw [← sub_eq_add_neg]
      simp [Service.reply,sub_encode]
    · simp only [add_zero]
      rw [show zero = encode 0 from rfl]
      simp [Service.reply,add_encode]
  have hf := IndexFold.output_exact size term ((C,p),(1,zero)) ref
    (by simp [ref,prefixValue,show zero=encode 0 from rfl])
    (fun i _ => within_width (partial_width x bal cap h hr v hlen i) hsmall) ht hreply
  let s := -CutNumerator.headSum x cap v
  have hf' : IndexFold.output size term ((C,p),(1,zero)) = (1,encode s) := by
    rw [hf,hs]
    exact congrArg (fun q => (1,encode q)) (partial_final x cap v)
  have hsw := partial_width x bal cap h hr v hlen (x.inc v).length
  rw [partial_final] at hsw
  have ha := within_width hsw hsmall
  have hb := within_width (bal_width x bal cap h hr v) hsmall
  have hv : RatWidth (resultWidth W) (s+bal v) :=
    (hsw.add (bal_width x bal cap h hr v)).mono (by unfold resultWidth; omega)
  have hr' : Service.reply (1,encode s,encode (bal v)) = Service.scalar (encode (s+bal v)) := by
    simp [Service.reply,add_encode]
  have hg : Guard.run (C,1,encode s,encode (bal v)) = Service.scalar (encode (s+bal v)) := by
    rw [Guard.run_exact ha hb (by rw [hr']; exact within_width hv hc),hr']
  unfold RowBatch.rowResult
  change (min (IndexFold.output size term ((C,p),(1,zero))).1
    (Guard.run (C,post (RowBatch.header (prepare (pack x bal cap C)) v.val)
      (IndexFold.output size term ((C,p),(1,zero))).2)).1,
    (Guard.run (C,post (RowBatch.header (prepare (pack x bal cap C)) v.val)
      (IndexFold.output size term ((C,p),(1,zero))).2)).2.1) = _
  rw [hf',header_orig x bal cap]
  change (min 1 (Guard.run (C,1,encode s,encode (bal v))).1,
    (Guard.run (C,1,encode s,encode (bal v))).2.1) = _
  rw [hg]
  have he : s+bal v = bal v - CutNumerator.headSum x cap v := by unfold s; ring
  rw [he]
  rfl

theorem mid_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (e : Fin m)
    (hc : 2^(resultWidth W) ≤ C) :
    RowBatch.rowResult size term view post (prepare (pack x bal cap C)) (n+e.val) =
      (1,encode (cap e)) := by
  have hsmall : 2^(12*W+7) ≤ C :=
    (Nat.pow_le_pow_right (by decide) (by unfold resultWidth; omega)).trans hc
  have hb := within_width (cap_width x bal cap h hr e) hsmall
  have hr' : Service.reply (1,zero,encode (cap e)) = Service.scalar (encode (cap e)) := by
    rw [show zero = encode 0 from rfl]
    simp [Service.reply,add_encode]
  have hg : Guard.run (C,1,zero,encode (cap e)) = Service.scalar (encode (cap e)) := by
    rw [Guard.run_exact (Guard.zero_within _) hb (by rw [hr']; exact hb),hr']
  unfold RowBatch.rowResult RowBatch.rowInput
  rw [header_mid x bal cap]
  have ho : IndexFold.output size term
      (((prepare (pack x bal cap C)).1,view (prepare (pack x bal cap C)).2.1
        (n+e.val,0,0,encode (cap e))),(1,zero)) = (1,zero) := by
    simp [IndexFold.output,size,view]
  rw [ho]
  change (min 1 (Guard.run (C,1,zero,encode (cap e))).1,
    (Guard.run (C,1,zero,encode (cap e))).2.1) = _
  rw [hg]
  rfl

/-- Each split vertex is computed exactly once, including isolated
vertices and midpoints with zero capacity residual. -/
theorem output_exact {P D W C : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (hi : ∀ v, (x.inc v).length ≤ 2^W)
    (hc : 2^(resultWidth W) ≤ C) :
    output (pack x bal cap C) = List.ofFn (fun u : Fin (n+m) =>
      (1,encode (CutNumerator.vertex x bal cap u))) := by
  unfold output RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  change ((List.range (prepare (pack x bal cap C)).2.2.1).map
    (RowBatch.rowResult size term view post (prepare (pack x bal cap C)))) = _
  rw [prepare_count]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    let u : Fin (n+m) := ⟨i,by simpa using h₂⟩
    have he (u : Fin (n+m)) : RowBatch.rowResult size term view post
        (prepare (pack x bal cap C)) u.val = (1,encode (CutNumerator.vertex x bal cap u)) := by
      refine Fin.addCases (fun v => ?_) (fun e => ?_) u
      · simpa [CutNumerator.vertex,finSumFinEquiv_symm_apply_castAdd] using
          orig_exact x bal cap h hr v (hi v) hc
      · simpa [CutNumerator.vertex,finSumFinEquiv_symm_apply_natAdd] using
          mid_exact x bal cap h hr e hc
    simpa [u] using he u

end BlockFlow.Impl.BuildWords.VertexNumerator
