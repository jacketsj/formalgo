import Engine.Library.SparseCrossingsRep

/-! The sparse membership join is exactly the opposite-vertex
predicate for each actual occurrence. The final CSR table preserves
each surviving event tag in its original row order. -/

namespace Engine.Library.SparseCrossings
open Engine Engine.Library Engine.Library.FlatRuns

-- The representation proof unfolds the retained sparse stages.
set_option maxHeartbeats 2000000

private theorem member_key_iff (N : Nat) (rs : List (List Nat)) (hN : 0<N)
    (h : ∀ r∈rs,∀ v∈r,v<N) (i v : Nat) (hi : i<rs.length) (hv : v<N) :
    i*N+v ∈ CSR.encodeRows N 0 rs ↔ v ∈ rs[i] := by
  rw [CSR.mem_encodeRows]
  constructor
  · rintro ⟨j,w,hw,he⟩
    have hwl := h _ (List.getElem_mem j.isLt) w hw
    have hd := CSR.key_decode N j.val w hN hwl
    have hvd := CSR.key_decode N i v hN hv
    simp only [Nat.zero_add] at he
    have hj : i = j.val := by
      have hh := congrArg (fun a => a/N) he
      rw [hvd.1,hd.1] at hh
      exact hh
    have hw' : v=w := by
      have hh := congrArg (fun a => a%N) he
      rw [hvd.2,hd.2] at hh
      exact hh
    subst i
    subst v
    exact hw
  · intro hm
    exact ⟨⟨i,hi⟩,v,hm,by simp⟩

private theorem opposite_decode (N T k a : Nat) (hN : 0<N) (hT : 0<T) (ha : a<N*T) :
    (k*(N*T)+a)/(N*T)*N+(k*(N*T)+a)%N = k*N+a%N := by
  rw [(CSR.key_decode (N*T) k a (Nat.mul_pos hN hT) ha).1]
  have he : k*(N*T)+a = N*(k*T)+a := by ring
  rw [he,Nat.mul_add_mod]

private theorem strip_decode (N T k a : Nat) (hN : 0<N) :
    (k*(N*T)+a)/N = k*T+a/N := by
  rw [show k*(N*T)+a = a+N*(k*T) by ring, Nat.add_mul_div_left _ _ hN]
  omega

private theorem filter_strip (N T : Nat) (hN : 0<N) (hT : 0<T)
    (inc rs : List (List Nat)) (s : Nat) (memberKeys : List Nat)
    (hr : ∀ r∈inc,∀ a∈r,a<N*T)
    (hm : ∀ i (hi : i<rs.length) v, v<N → ((s+i)*N+v ∈ memberKeys ↔ v ∈ rs[i])) :
    ((CSR.encodeRows (N*T) s (rawRows rs inc)).filter (fun a =>
      decide (a/(N*T)*N+a%N ∉ memberKeys))).map (fun a => a/N) =
        CSR.encodeRows T s (crossingRows N rs inc) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have hraw : rawRows (r::rs) inc =
        (r.flatMap (fun v => (inc[v]?).getD [])) :: rawRows rs inc := rfl
    have hc : crossingRows N (r::rs) inc =
        (((r.flatMap (fun v => (inc[v]?).getD [])).filter
          (fun a => decide (a%N ∉ r))).map (fun a => a/N)) :: crossingRows N rs inc := rfl
    rw [hraw,hc,CSR.encodeRows,CSR.encodeRows,List.filter_append,List.map_append]
    have htail (i : Nat) (hi : i<rs.length) (v : Nat) (hv : v<N) :
        (s+1+i)*N+v ∈ memberKeys ↔ v ∈ rs[i] := by
      have he := hm (i+1) (by simp; omega) v hv
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he
    rw [ih (s+1) htail]
    congr 1
    rw [List.filter_map,List.map_map,List.map_map]
    congr 1
    · funext a
      exact strip_decode N T s a hN
    · apply List.filter_congr
      intro a ha
      have hab : a<N*T := rawRows_bound N T [r] inc hr _ (by simp [rawRows]) a ha
      have hv := Nat.mod_lt a hN
      have he := hm 0 (by simp) (a%N) hv
      simp only [Nat.add_zero,List.getElem_cons_zero] at he
      simp only [Function.comp_apply,opposite_decode N T s a hN hT hab,he]

theorem crossingRows_bound (N T : Nat) (rs inc : List (List Nat)) (hN : 0<N)
    (h : ∀ r∈inc,∀ a∈r,a<N*T) : ∀ r∈crossingRows N rs inc,∀ a∈r,a<T := by
  intro r hr a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have hb' := List.mem_of_mem_filter hb
  have hbound := rawRows_bound N T [q] inc h _ (by simp [rawRows]) b hb'
  exact (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using hbound)

theorem flagFilter_exact (z : CandidateOut)
    (hm : ∀ a ∈ (flagInput z).2.1, a ≤ (flagInput z).1)
    (hq : ∀ a ∈ (flagInput z).2.2, a ≤ (flagInput z).1) :
    filtered (flagStage z) =
      z.2.2.2.2.filter (fun a => decide (oppositeKey z a ∉ z.2.2.2.1)) := by
  have hflags := SparseMembership.output_exact (flagInput z) hm hq

  unfold filtered flagStage
  change FlagFilter.output (z.2.2.2.2,SparseMembership.output (flagInput z)) = _
  rw [hflags]
  change FlagFilter.output (z.2.2.2.2,
    (z.2.2.2.2.map (oppositeKey z)).map (fun q => if q∈z.2.2.2.1 then 1 else 0)) = _
  rw [List.map_map]
  have he : ((fun q => if q∈z.2.2.2.1 then 1 else 0) ∘ oppositeKey z) =
    fun a => if decide (oppositeKey z a ∉ z.2.2.2.1) then 0 else 1 := by
    funext a
    by_cases h : oppositeKey z a ∈ z.2.2.2.1 <;> simp [h]
  rw [he,FlagFilter.output_map]

/-- Exact ordered crossing-event CSR for represented source members
and incidences, without distinctness assumptions. -/
theorem output_pack (N T : Nat) (rs inc : List (List Nat)) (hN : 0<N) (hT : 0<T)
    (hm : ∀ r∈rs,∀ v∈r,v<N) (hi : ∀ r∈rs,∀ v∈r,v < inc.length)
    (hr : ∀ r∈inc,∀ a∈r,a<N*T) :
    output (pack N T rs inc) = (Segments.encode rs,Segments.encode (crossingRows N rs inc)) := by
  let x := pack N T rs inc
  let z := candidateStage (memberStage x)
  have hmem : z.2.2.2.1 = CSR.encodeRows N 0 rs := memberStage_pack N T rs inc
  have hcan : z.2.2.2.2 = CSR.encodeRows (N*T) 0 (rawRows rs inc) :=
    candidateStage_pack N T rs inc hN hm hi
  have hbound : (flagInput z).1=rs.length*N := by
    change (Segments.encode rs).1.length*N=_
    rw [Segments.encode_count]
  have hm' (a : Nat) (ha : a ∈ (flagInput z).2.1) : a ≤ (flagInput z).1 := by
    change a ∈ z.2.2.2.1 at ha
    rw [hmem,CSR.mem_encodeRows] at ha
    obtain ⟨k,v,hv,rfl⟩ := ha
    have hv' := hm _ (List.getElem_mem k.isLt) v hv
    rw [hbound,Nat.zero_add]
    exact (show k.val*N+v≤(k.val+1)*N by rw [Nat.succ_mul]; omega).trans
      (Nat.mul_le_mul_right _ k.isLt)
  have hq' (q : Nat) (hq : q ∈ (flagInput z).2.2) : q ≤ (flagInput z).1 := by
    change q ∈ z.2.2.2.2.map (oppositeKey z) at hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    rw [hcan,CSR.mem_encodeRows] at ha
    obtain ⟨k,v,hv,rfl⟩ := ha
    have hv' := rawRows_bound N T rs inc hr _ (List.getElem_mem k.isLt) v hv
    change ((0+k.val)*(N*T)+v)/(N*T)*N+((0+k.val)*(N*T)+v)%N ≤ _
    rw [opposite_decode N T _ _ hN hT hv',hbound,Nat.zero_add]
    have hk : k.val<rs.length := by simpa [rawRows] using k.isLt
    have hmod := Nat.mod_lt v hN
    exact (show k.val*N+v%N≤(k.val+1)*N by rw [Nat.succ_mul]; omega).trans
      (Nat.mul_le_mul_right _ hk)
  have hfilter := flagFilter_exact z hm' hq'
  have hstrip : strip (filterStage (flagStage z)) = CSR.encodeRows T 0 (crossingRows N rs inc) := by
    unfold strip filterStage
    rw [hfilter]
    change (z.2.2.2.2.filter (fun a => decide (a/(N*T)*N+a%N ∉ z.2.2.2.1))).map (fun a => a/N) = _
    rw [hcan,hmem]
    exact filter_strip N T hN hT inc rs 0 _ hr
      (fun i hi v hv => by simpa using member_key_iff N rs hN hm i v hi hv)
  change finalStage (flagStage z) = _
  unfold finalStage
  rw [hstrip]
  change (Segments.encode rs,CSR.output (T,(Segments.encode rs).1.length,
    CSR.encodeRows T 0 (crossingRows N rs inc))) = _
  rw [Segments.encode_count,← show (crossingRows N rs inc).length = rs.length from by simp [crossingRows],
    CSR.output_encodeRows T _ hT (crossingRows_bound N T rs inc hN hr)]

end Engine.Library.SparseCrossings
