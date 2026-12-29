import Engine.Library.HeapWordsLive

/-! Arbitrary-word queue calls retain a fixed scalar depth.
Their comparison count is bounded by the number of physical
descent slots, whether or not the represented heap is valid. -/

namespace Engine.Library.HeapWords

open Engine MachineKit.Control

variable {M : Nat}

theorem count_le (x : Input) : (counted x).2 ≤ depth x := by
  have h (i : Nat) : ((List.range i).foldl downStep (x,0)).2 ≤ i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have hstep (z : Down) : (downStep z i).2 ≤ z.2+1 := by unfold downStep; dsimp only; split_ifs <;> omega
      exact (hstep _).trans (by omega)
  exact h _

-- Sketch: The singleton allocation increases the occupied
-- count by one, so the merge starts within one extra unit.
-- The two passes each add their fixed depth to the live bound.
theorem push_live (x : PushInput) (hm : 1 < M) (h : SizeOK M x) :
    SizeOK (M+2*x.1.1+1) (pushResult x).1 := by
  obtain ⟨hq,hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hd,hrest⟩ := SizeOK.pair_iff.mp hq
  obtain ⟨hr,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨ha,hf⟩ := SizeOK.pair_iff.mp hrest
  let r : Node := ((1,x.2),0,0)
  have hrow : SizeOK (M+1) r := SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),hi.widen (by omega)⟩,SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),SizeOK.nat_iff.mpr (by omega)⟩⟩
  obtain ⟨hroot,hnew⟩ := SizeOK.pair_iff.mp (allocate_live _ r hm ha hrow)
  have hprep : SizeOK (M+1) (pushPrepare x) :=
    SizeOK.pair_iff.mpr ⟨hd.widen (by omega),SizeOK.pair_iff.mpr ⟨hroot,SizeOK.pair_iff.mpr ⟨hr.widen (by omega),SizeOK.pair_iff.mpr ⟨hnew,hf.widen (by omega)⟩⟩⟩⟩
  have hout := (SizeOK.pair_iff.mp (counted_live _ (by omega) hprep)).1
  change SizeOK (M+1+2*x.1.1) _ at hout
  exact SizeOK.pair_iff.mpr ⟨hd.widen (by omega),hout.widen (by omega)⟩

theorem push_count (x : PushInput) : (pushResult x).2 ≤ x.1.1 := count_le (pushPrepare x)

-- Sketch: Pop reads both child references and the existing
-- label. Neither read increases size, and the merge retains
-- the same depth bound as an ordinary heap operation.
theorem pop_live (q : QueueState) (hm : 1 < M) (h : SizeOK M q) :
    SizeOK (M+2*q.1) (popResult q).1 ∧ SizeOK M (popResult q).2.1 := by
  obtain ⟨hd,hrest⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hr,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨ha,hf⟩ := SizeOK.pair_iff.mp hrest
  have hrow := read_live q.2.2.1 q.2.1 hm ha
  obtain ⟨hlabel,hkids⟩ := SizeOK.pair_iff.mp hrow
  obtain ⟨_,hitem⟩ := SizeOK.pair_iff.mp hlabel
  obtain ⟨hl,hr'⟩ := SizeOK.pair_iff.mp hkids
  have hprep : SizeOK M (popPrepare q).1 := SizeOK.pair_iff.mpr ⟨hd,SizeOK.pair_iff.mpr ⟨hl,SizeOK.pair_iff.mpr ⟨hr',SizeOK.pair_iff.mpr ⟨ha,hf⟩⟩⟩⟩
  have hout := (SizeOK.pair_iff.mp (counted_live _ hm hprep)).1
  exact ⟨SizeOK.pair_iff.mpr ⟨hd.widen (by omega),hout⟩,hitem⟩

theorem pop_count (q : QueueState) : (popResult q).2.2 ≤ q.1 := count_le (popPrepare q).1

end Engine.Library.HeapWords
