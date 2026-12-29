import Engine.Library.ShortcutControlWords
import Engine.Library.HeapQueueLive
import Engine.Library.ShortcutStoreLive

/-! # Affine size bound for every shortcut microstep

Even malformed states only copy existing labels, update counters,
decrease grid amounts, or create a heap rank bounded by the fixed
physical merge depth. Consequently repeated microsteps use a linear
size envelope in the consumed fuel and original public depth. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library MachineKit.Control

variable {M : Nat}

theorem state_parts {x : State} (h : SizeOK M x) : SizeOK M x.1 ∧ SizeOK M (counts x) ∧ SizeOK M (store x) ∧ SizeOK M (active x) ∧ SizeOK M (touched x) := by
  obtain ⟨hq,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hc,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hs,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨ha,ht⟩ := SizeOK.pair_iff.mp h
  exact ⟨hq,hc,hs,ha,ht⟩

theorem state_size {x : State} (hq : SizeOK M x.1) (hc : SizeOK M (counts x)) (hs : SizeOK M (store x)) (ha : SizeOK M (active x)) (ht : SizeOK M (touched x)) : SizeOK M x :=
  SizeOK.pair_iff.mpr ⟨hq,SizeOK.pair_iff.mpr ⟨hc,SizeOK.pair_iff.mpr ⟨hs,SizeOK.pair_iff.mpr ⟨ha,ht⟩⟩⟩⟩

theorem counts_bounds {x : State} (h : SizeOK M (counts x)) :
    fuel x < M ∧ flag x < M ∧ phase x < M ∧ vertex x < M ∧ vertices x < M ∧ remaining x < M ∧ seedCursor x < M ∧ notificationCount x < M ∧ notificationCursor x < M ∧ pairs x < M ∧ skipped x < M ∧ pushes x < M ∧ pops x < M ∧ comparisons x < M := by
  change SizeOK M (fuel x,flag x,phase x,vertex x,vertices x,remaining x,seedCursor x,notificationCount x,notificationCursor x,pairs x,skipped x,pushes x,pops x,comparisons x) at h
  simpa only [SizeOK.pair_iff,SizeOK.nat_iff] using h

-- Sketch: The ordinary transition writes bounded counters
-- and carries the supplied already-bounded array updates.
theorem plain_live (x : State) (f p v rem tc ti a b : Nat) (s : ShortcutStoreWords.Store) (on ts : List Nat)
    (hm : 1 < M) (hx : SizeOK M x) (hf : f < M+4) (hp : p < M+4) (hv : v < M+4) (hr : rem < M+4)
    (htc : tc < M+4) (hti : ti < M+4) (ha : a < M+4) (hb : b < M+4)
    (hs : SizeOK (M+4) s) (hon : SizeOK (M+4) on) (hts : SizeOK (M+4) ts) :
    SizeOK (M+4) (plain x f p v rem tc ti a b s on ts) := by
  obtain ⟨hq,hc,_,_,_⟩ := state_parts hx
  rcases counts_bounds hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
  apply state_size (x := plain x f p v rem tc ti a b s on ts) (hq.widen (by omega)) _ hs hon hts
  change SizeOK (M+4) (fuel x-1,f,p,v,vertices x,rem,seedCursor x,tc,ti,a,b,pushes x,pops x,comparisons x)
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  omega

theorem phase_live (x : State) (f p : Nat) (hm : 1 < M) (hx : SizeOK M x) (hf : f ≤ 3) (hp : p ≤ 3) : SizeOK (M+4) (phaseChange x f p) := by
  obtain ⟨_,hc,hs,ha,ht⟩ := state_parts hx
  rcases counts_bounds hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
  unfold phaseChange
  apply plain_live _ _ _ _ _ _ _ _ _ _ _ _ hm hx <;> try omega
  · exact hs.widen (by omega)
  · exact ha.widen (by omega)
  · exact ht.widen (by omega)

-- Sketch: Skip and splice touch only the selected heads.
-- All written terminal notification labels are old slot
-- endpoints. The physical store lemma covers every branch.
theorem pair_live (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK (M+4) (pairStep x) := by
  obtain ⟨_,hc,hs,ha,ht⟩ := state_parts hx
  rcases counts_bounds hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
  let s := store x
  let i := ShortcutStoreWords.inHead s (vertex x)
  let j := ShortcutStoreWords.outHead s (vertex x)
  have hrow₁ := ShortcutStoreWords.slot_live s i hm hs
  have hrow₂ := ShortcutStoreWords.slot_live s j hm hs
  have htail : SizeOK M (ShortcutStoreWords.tail (ShortcutStoreWords.slot s i).2.1) :=
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hrow₁).2).1).1
  have hhead : SizeOK M (ShortcutStoreWords.head (ShortcutStoreWords.slot s j).2.1) :=
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hrow₂).2).1).2).1
  have hnt : SizeOK M (((touched x).set (notificationCount x) (ShortcutStoreWords.tail (ShortcutStoreWords.slot s i).2.1)).set (notificationCount x+1) (ShortcutStoreWords.head (ShortcutStoreWords.slot s j).2.1)) :=
    SizeOK.set (SizeOK.set ht htail) hhead
  unfold pairStep
  dsimp only
  split_ifs
  · refine plain_live _ _ _ _ _ _ _ _ _ _ _ _ hm hx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (hs.widen (by omega)) ((SizeOK.set (i := vertex x) ha (SizeOK.nat_iff.mpr (by omega))).widen (by omega)) (ht.widen (by omega)) <;> omega
  · exact phase_live _ _ _ hm hx (by omega) (by omega)
  · refine plain_live _ _ _ _ _ _ _ _ _ _ _ _ hm hx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ((ShortcutStoreWords.skipIn_live _ _ hm hs).widen (by omega)) (ha.widen (by omega)) (ht.widen (by omega)) <;> omega
  · exact phase_live _ _ _ hm hx (by omega) (by omega)
  · refine plain_live _ _ _ _ _ _ _ _ _ _ _ _ hm hx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ((ShortcutStoreWords.skipOut_live _ _ hm hs).widen (by omega)) (ha.widen (by omega)) (ht.widen (by omega)) <;> omega
  · refine plain_live _ _ _ _ _ _ _ _ _ _ _ _ hm hx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (ShortcutStoreWords.splice_live _ _ _ hm hs) (ha.widen (by omega)) (hnt.widen (by omega)) <;> omega
  · exact phase_live _ _ _ hm hx (by omega) (by omega)

theorem plainStep_live (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK (M+4) (plainStep x) := by
  obtain ⟨_,hc,hs,ha,ht⟩ := state_parts hx
  rcases counts_bounds hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
  unfold plainStep
  split_ifs
  · exact phase_live _ _ _ hm hx (by omega) (by omega)
  · exact phase_live _ _ _ hm hx (by omega) (by omega)
  · exact phase_live _ _ _ hm hx (by omega) (by omega)
  · exact pair_live x hm hx
  · refine plain_live _ _ _ _ _ _ _ _ _ _ _ _ hm hx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (hs.widen (by omega)) (ha.widen (by omega)) (ht.widen (by omega)) <;> omega
  · exact phase_live _ _ _ hm hx (by omega) (by omega)
  · exact phase_live _ _ _ hm hx (by omega) (by omega)

-- Sketch: A snapshot consists of one existing selected
-- vertex label and a single stored degree, both within M.
theorem push_prepare_live (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK M (pushPrepare x).1 := by
  obtain ⟨hq,hc,hs,_,ht⟩ := state_parts hx
  have hv : SizeOK M (if phase x=0 then seedCursor x else notification x) := by
    split
    · exact SizeOK.nat_iff.mpr (counts_bounds hc).2.2.2.2.2.2.1
    · exact ShortcutStoreWords.read_live _ _ hm ht
  have hd := ShortcutStoreWords.read_live _ (if phase x=0 then seedCursor x else notification x) hm (ShortcutStoreWords.store_parts hs).2.2.2.2
  exact SizeOK.pair_iff.mpr ⟨hq,SizeOK.pair_iff.mpr ⟨hv,hd⟩⟩

-- Sketch: The heap subprogram consumes at most twice its
-- public depth in extra value size. Its comparison count
-- cannot exceed that depth, so aggregate counters remain
-- within the same affine allowance.
theorem pushStep_live (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK (M+2*x.1.1+5) (pushStep x) := by
  obtain ⟨hq,hc,hs,ha,ht⟩ := state_parts hx
  rcases counts_bounds hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
  let z := HeapWords.pushResult (pushPrepare x).1
  have hheap : SizeOK (M+2*x.1.1+1) z.1 := HeapWords.push_live _ hm (push_prepare_live x hm hx)
  have hcmp : z.2 ≤ x.1.1 := HeapWords.push_count _
  apply state_size (x := pushStep x) (hheap.widen (by omega)) _ (hs.widen (by omega)) (ha.widen (by omega)) (ht.widen (by omega))
  change SizeOK (M+2*x.1.1+5) (fuel x-1,flag x,phase x,vertex x,vertices x,remaining x,
    if phase x=0 then seedCursor x+1 else seedCursor x,notificationCount x,
    if phase x=3 then notificationCursor x+1 else notificationCursor x,pairs x,skipped x,pushes x+1,pops x,comparisons x+z.2)
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  split_ifs <;> omega

theorem popStep_live (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK (M+2*x.1.1+5) (popStep x) := by
  obtain ⟨hq,hc,hs,ha,ht⟩ := state_parts hx
  rcases counts_bounds hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
  let z := HeapWords.popResult x.1
  obtain ⟨hheap,hitem⟩ := HeapWords.pop_live _ hm hq
  have hv : z.2.1.1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hitem).1
  have hcmp : z.2.2 ≤ x.1.1 := HeapWords.pop_count _
  apply state_size (x := popStep x) (hheap.widen (by omega)) _ (hs.widen (by omega)) (ha.widen (by omega)) (ht.widen (by omega))
  change SizeOK (M+2*x.1.1+5) (fuel x-1,flag x,if _ = 1 then 2 else 1,if _ = 1 then z.2.1.1 else vertex x,
    vertices x,remaining x,seedCursor x,0,0,pairs x,skipped x,pushes x,pops x+1,comparisons x+z.2.2)
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  split_ifs <;> omega

theorem step_live (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK (M+2*x.1.1+5) (step x) := by
  unfold step
  split
  · exact pushStep_live x hm hx
  · split
    · exact popStep_live x hm hx
    · exact (plainStep_live x hm hx).widen (by omega)

end Engine.Library.ShortcutControlWords
