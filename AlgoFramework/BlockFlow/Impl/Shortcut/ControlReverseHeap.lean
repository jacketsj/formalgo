import BlockFlow.Impl.Shortcut.ControlHeapRep
import BlockFlow.Impl.Shortcut.ControlLocalPhase

/-! The corrected reverse snapshot cursor uses the same
exact heap representation and merge count. A pop in the
selection phase makes a live/stale decision using precisely
the represented active bit and current degree. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] {k : Nat}

-- Sketch: Reverse reading changes which snapshot is supplied
-- to the same physical push. The exact mapped-heap theorem
-- preserves its tie order and counted comparisons.
theorem reverse_push_exact {idx : V ↪ Fin k} {x : ShortcutControlWords.State} {h : Leftist.Heap (V × Nat)}
    (hh : heapRep idx x h) (hv : Leftist.Valid Prod.snd h) (a : V × Nat)
    (ha : (reversePrepare x).1.2 = HeapWords.item (fun v => (idx v).val) a)
    (hd : 1+Leftist.rank h ≤ x.1.1) (hc : HeapWords.room x.1 (1+x.1.1)) :
    heapRep idx (reversePush x) (Leftist.pushCount Prod.snd a h).1 ∧
      comparisons (reversePush x) = comparisons x + (Leftist.pushCount Prod.snd a h).2 ∧
      (reversePush x).1.2.2.1.1 ≤ x.1.2.2.1.1+1+x.1.1 ∧
      (reversePush x).1.2.2.1.2.length = x.1.2.2.1.2.length ∧
      (reversePush x).1.2.2.2.length = x.1.2.2.2.length ∧ (reversePush x).1.1 = x.1.1 := by
  let f := fun v => (idx v).val
  obtain ⟨hr,hcomp,hcur,hlen,hfr,hdepth⟩ := HeapWords.push_exact x.1 (HeapWords.item f a) hh (HeapWords.index_valid f h hv)
    (by simpa only [HeapWords.index_rank] using hd) hc
  have he : (reversePrepare x).1 = (x.1,HeapWords.item f a) := Prod.ext rfl ha
  rw [HeapWords.index_push f a h] at hr hcomp
  unfold reversePush
  rw [he]
  exact ⟨hr,by change comparisons x + (HeapWords.pushResult (x.1,HeapWords.item f a)).2 = _; rw [hcomp],hcur,hlen,hfr,hdepth⟩

-- Sketch: Any represented valid heap with at most C
-- entries has rank at most the ceiling logarithm of C+1.
-- This supplies the fixed public depth of every merge.
theorem rank_cap {h : Leftist.Heap (V × Nat)} (hv : Leftist.Valid Prod.snd h) (C H : Nat)
    (hc : (Leftist.contents h).length ≤ C) (hH : 2*Nat.clog 2 (C+1)+2 ≤ H) : Leftist.rank h ≤ H/2 := by
  have hs := Leftist.rank_bound Prod.snd h hv
  have hpow := Nat.le_pow_clog (by decide : 1<2) (C+1)
  have hq : (2:Nat)^Leftist.rank h ≤ 2^Nat.clog 2 (C+1) := hs.trans ((Nat.add_le_add_right hc 1).trans hpow)
  have hr : Leftist.rank h ≤ Nat.clog 2 (C+1) := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hq
  omega

-- Sketch: A represented nonempty root forces a heap pop
-- in phase one. The physical live test reads exactly the
-- logical active bit and current degree through their
-- representation functions.
theorem select_pop_step {D : Nat} {idx : V ↪ Fin k} {x : WordState} {t : ArcStore V}
    (h : Rep D idx (store x) t) {on : V → Bool} (ha : activeRep idx x on) (hp : phase x=1)
    {j : Nat} {v : V} {d : Nat} {l r : Leftist.Heap (V × Nat)}
    (hh : heapRep idx x (.node j (v,d) l r)) (hv : Leftist.Valid Prod.snd (.node j (v,d) l r))
    (hd : Leftist.rank l+Leftist.rank r ≤ x.1.1) (hc : HeapWords.room x.1 x.1.1) :
    let y := reverseStep x
    let good : Bool := on v && decide (d=t.degrees v)
    heapRep idx y (Leftist.merge Prod.snd l r).1 ∧
      phase y = (if good then 2 else 1) ∧ vertex y = (if good then (idx v).val else vertex x) ∧
      flag y=flag x ∧ notificationCount y=0 ∧ notificationCursor y=0 ∧
      store y=store x ∧ active y=active x ∧ touched y=touched x ∧ remaining y=remaining x ∧ vertices y=vertices x ∧ seedCursor y=seedCursor x ∧
      pairs y=pairs x ∧ skipped y=skipped x ∧ pushes y=pushes x ∧ pops y=pops x+1 ∧
      comparisons y=comparisons x+(Leftist.merge Prod.snd l r).2 ∧
      y.1.2.2.1.1 ≤ x.1.2.2.1.1+x.1.1 ∧ y.1.2.2.1.2.length=x.1.2.2.1.2.length ∧
      y.1.2.2.2.length=x.1.2.2.2.length ∧ y.1.1=x.1.1 := by
  have hroot : x.1.2.1 ≠ 0 := fun he => by have := (heap_empty hh).mp he; cases this
  have hstep : reverseStep x=popStep x := by simp [reverseStep,reversePushNeeded,needPop,hp,hroot]
  rw [hstep]
  obtain ⟨hheap,hlabel,hcharge,hcur,hlen,hframes,hdepth⟩ := pop_exact hh hv hd hc
  have hgood : (if activeAt x (idx v).val then if ShortcutStoreWords.degree (store x) (idx v).val=d then 1 else 0 else 0)=1 ↔ on v=true ∧ d=t.degrees v := by
    by_cases hact : activeAt x (idx v).val
    · have h₁ := (ha v).mp hact
      rw [if_pos hact]
      by_cases hdeg : ShortcutStoreWords.degree (store x) (idx v).val = d
      · rw [if_pos hdeg]
        exact ⟨fun _ => ⟨h₁,(h.deg v).symm.trans hdeg |>.symm⟩,fun _ => rfl⟩
      · rw [if_neg hdeg]
        refine ⟨fun he => (Nat.zero_ne_one he).elim,fun he => False.elim (hdeg ((h.deg v).trans he.2.symm))⟩
    · rw [if_neg hact]
      exact ⟨fun he => (Nat.zero_ne_one he).elim,fun he => False.elim (hact ((ha v).mpr he.1))⟩
  have hphase : phase (popStep x) = (if (on v=true ∧ d=t.degrees v) then 2 else 1) := by
    unfold popStep popFinish
    change (if (if activeAt x (HeapWords.popResult x.1).2.1.1 then if ShortcutStoreWords.degree (store x) (HeapWords.popResult x.1).2.1.1=(HeapWords.popResult x.1).2.1.2 then 1 else 0 else 0)=1 then 2 else 1) = _
    rw [hlabel]
    change (if (if activeAt x (idx v).val then if ShortcutStoreWords.degree (store x) (idx v).val=d then 1 else 0 else 0)=1 then 2 else 1) = _
    by_cases he : on v=true ∧ d=t.degrees v
    · rw [if_pos he,if_pos (hgood.mpr he)]
    · rw [if_neg he,if_neg (fun h => he (hgood.mp h))]
  have hvertex : vertex (popStep x) = (if (on v=true ∧ d=t.degrees v) then (idx v).val else vertex x) := by
    unfold popStep popFinish
    change (if (if activeAt x (HeapWords.popResult x.1).2.1.1 then if ShortcutStoreWords.degree (store x) (HeapWords.popResult x.1).2.1.1=(HeapWords.popResult x.1).2.1.2 then 1 else 0 else 0)=1 then (HeapWords.popResult x.1).2.1.1 else vertex x) = _
    rw [hlabel]
    change (if (if activeAt x (idx v).val then if ShortcutStoreWords.degree (store x) (idx v).val=d then 1 else 0 else 0)=1 then (idx v).val else vertex x) = _
    by_cases he : on v=true ∧ d=t.degrees v
    · rw [if_pos he,if_pos (hgood.mpr he)]
    · rw [if_neg he,if_neg (fun h => he (hgood.mp h))]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hheap,hphase,hvertex,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hcharge,hcur,hlen,hframes,hdepth⟩

end BlockFlow.Impl.Shortcut.StoreWords
