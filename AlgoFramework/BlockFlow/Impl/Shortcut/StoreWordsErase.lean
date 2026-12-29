import BlockFlow.Impl.Shortcut.StoreWordsInsert

/-! Erasing a live slot changes just its flag and its two
live incidence degree cells. Both chain links stay intact,
which is essential for amortized dead-head cleanup. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

-- Sketch: The erased row remains allocated with precisely
-- its old record and old link pointers; only the flag changes.
theorem erase_self (s : Store) (i : Nat) (hr : used s ≤ (slots s).length) (hi : i < used s)
    (ha : (slot s (i+1)).1 = 1) : slot (Engine.Library.ShortcutStoreWords.erase s (i+1)) (i+1) = (0,(slot s (i+1)).2) := by
  rw [slot_at _ _ (by rw [erase_used]; exact hi)]
  unfold erase
  have hidx : i < s.2.1.length := hi.trans_le hr
  simp [ha,slots,Coordinates.read,List.getElem?_set_self hidx]

theorem erase_other (s : Store) (i j : Nat) (hj : j < used s) (hne : j ≠ i) :
    slot (Engine.Library.ShortcutStoreWords.erase s (i+1)) (j+1) = slot s (j+1) := by
  rw [slot_at _ _ (by rw [erase_used]; exact hj),slot_at _ _ hj]
  unfold erase
  dsimp only
  split
  · simp [slots,Coordinates.read,List.getElem?_set_ne (Ne.symm hne)]
  · rfl

-- Sketch: Each decrement is an ordinary bounded coordinate
-- write, even if the two endpoint coordinates coincide.
theorem decDeg_eq {D : Nat} {idx : V ↪ Fin k} {r : Record} {a : Arc V} {s : Store} {t : ArcStore V}
    (h : Rep D idx s t) (ha : ArcRep D idx r a) (v : V) :
    Coordinates.read (decDeg (degrees s) r) (idx v).val = ArcStore.decDegree t.degrees a v := by
  unfold decDeg ArcStore.decDegree
  rw [ha.1,ha.2.1]
  let ds := (degrees s).set (idx a.tail).val (Coordinates.read (degrees s) (idx a.tail).val-1)
  have hds : ds.length = k := by simp [ds,h.degreeLength]
  have hd (w : V) : Coordinates.vector k ds (idx w) = Function.update t.degrees a.tail (t.degrees a.tail-1) w := by
    unfold ds
    rw [Coordinates.vector_set h.degreeLength]
    change (if idx w = idx a.tail then Coordinates.read (degrees s) (idx a.tail).val-1 else Coordinates.read (degrees s) (idx w).val) = _
    rw [show Coordinates.read (degrees s) (idx a.tail).val = t.degrees a.tail from h.deg _,show Coordinates.read (degrees s) (idx w).val = t.degrees w from h.deg _]
    simp [Function.update_apply,idx.injective.eq_iff]
  change Coordinates.vector k (ds.set (idx a.head).val (Coordinates.vector k ds (idx a.head)-1)) (idx v) = _
  rw [Coordinates.vector_set hds,hd,hd]
  simp [Function.update_apply,idx.injective.eq_iff]

-- Sketch: The requested live flag becomes zero. Every
-- other row and every immutable chain link stays unchanged;
-- only its two live degree coordinates are decremented.
theorem erase_rep {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V} {a : Arc V} {i : Nat}
    (h : Rep D idx s t) (hi : i < t.slots.next) (ha : t.slots.get i = some a) :
    Rep D idx (Engine.Library.ShortcutStoreWords.erase s (i+1)) (t.erase i a) := by
  have hi' : i < used s := h.cursor.symm ▸ hi
  obtain ⟨hlive,hr⟩ := h.live hi ha
  have hnew := erase_self s i h.room hi' hlive
  have hu := erase_used s (i+1)
  have hlen := erase_lengths s (i+1)
  have hnext (dir : Bool) (j : Nat) (hj : j < used s) : next (Engine.Library.ShortcutStoreWords.erase s (i+1)) dir (j+1) = next s dir (j+1) := by
    unfold next
    by_cases he : j = i
    · subst j; rw [hnew]
    · rw [erase_other s i j hj he]
  refine ⟨hu.trans h.cursor,?_,hlen.2.1.trans h.inLength,hlen.2.2.1.trans h.outLength,hlen.2.2.2.trans h.degreeLength,?_,?_,?_⟩
  · rw [hu,hlen.1]; exact h.room
  · intro j hj
    rw [hu] at hj
    change SlotRep D idx (slot (Engine.Library.ShortcutStoreWords.erase s (i+1)) (j+1)) ((t.slots.erase i).get j)
    by_cases he : j = i
    · subst j; rw [hnew,t.slots.get_erase_self]; rfl
    · rw [erase_other s i j hj he,t.slots.get_erase_other he]
      exact h.records j hj
  · intro dir v
    have hh : endpointHead (Engine.Library.ShortcutStoreWords.erase s (i+1)) dir (idx v).val = endpointHead s dir (idx v).val := by
      cases dir <;> simp [endpointHead,inHead,outHead,Engine.Library.ShortcutStoreWords.erase,hlive,inHeads,outHeads]
    rw [hh]
    exact (h.adj dir v).transport hu.ge (hnext dir)
  · intro v
    change Coordinates.read (degrees (Engine.Library.ShortcutStoreWords.erase s (i+1))) (idx v).val = ArcStore.decDegree t.degrees a v
    rw [show degrees (Engine.Library.ShortcutStoreWords.erase s (i+1)) = decDeg (degrees s) (slot s (i+1)).2.1 by simp [Engine.Library.ShortcutStoreWords.erase,hlive,degrees]]
    exact decDeg_eq h hr v

end BlockFlow.Impl.Shortcut.StoreWords
