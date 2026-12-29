import BlockFlow.Impl.Shortcut.StoreWordsRep

/-! The linked physical insertion occupies one fresh row,
retaining all old record and stack references exactly. Its
two degree writes agree with the logical indexed store. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

-- Sketch: A fresh write differs from every previous slot
-- index, and the occupied range grows by one.
theorem insert_old (s : Store) (r : Record) (hr : used s < (slots s).length) {i : Nat} (hi : i < used s) :
    slot (Engine.Library.ShortcutStoreWords.insert s r) (i+1) = slot s (i+1) := by
  have hu : used (Engine.Library.ShortcutStoreWords.insert s r) = used s+1 := by unfold Engine.Library.ShortcutStoreWords.insert; rw [if_pos hr]; rfl
  rw [slot_at _ _ (by omega),slot_at _ _ hi]
  unfold Engine.Library.ShortcutStoreWords.insert
  rw [if_pos hr]
  change Coordinates.read ((slots s).set (used s) _) i = Coordinates.read (slots s) i
  unfold Coordinates.read
  rw [List.getElem?_set_ne (show used s ≠ i by omega)]

theorem insert_new (s : Store) (r : Record) (hr : used s < (slots s).length) :
    slot (Engine.Library.ShortcutStoreWords.insert s r) (used s+1) = (1,r,inHead s (head r),outHead s (tail r)) := by
  have hu : used (Engine.Library.ShortcutStoreWords.insert s r) = used s+1 := by unfold Engine.Library.ShortcutStoreWords.insert; rw [if_pos hr]; rfl
  rw [slot_at _ _ (by omega)]
  unfold Engine.Library.ShortcutStoreWords.insert
  rw [if_pos hr]
  change Coordinates.read ((slots s).set (used s) _) (used s) = _
  simp [Coordinates.read,List.getElem?_set_self hr]

-- Sketch: A directional head changes at precisely one
-- endpoint. Injectivity of the index map carries physical
-- coordinate equality to logical vertex equality.
theorem insert_head {D : Nat} {idx : V ↪ Fin k} {r : Record} {a : Arc V} {s : Store} {t : ArcStore V}
    (h : Rep D idx s t) (ha : ArcRep D idx r a) (hr : used s < (slots s).length) (dir : Bool) (v : V) :
    endpointHead (Engine.Library.ShortcutStoreWords.insert s r) dir (idx v).val =
      if v = a.endpoint dir then used s+1 else endpointHead s dir (idx v).val := by
  have ht := ha.1
  have hh := ha.2.1
  cases dir
  · change Coordinates.vector k (outHeads (Engine.Library.ShortcutStoreWords.insert s r)) (idx v) = _
    rw [show outHeads (Engine.Library.ShortcutStoreWords.insert s r) = (outHeads s).set (idx a.tail).val (used s+1) by simp [Engine.Library.ShortcutStoreWords.insert,hr,outHeads,ht]]
    rw [Coordinates.vector_set h.outLength]
    simp [Arc.endpoint,idx.injective.eq_iff,endpointHead,outHead,Coordinates.vector]
  · change Coordinates.vector k (inHeads (Engine.Library.ShortcutStoreWords.insert s r)) (idx v) = _
    rw [show inHeads (Engine.Library.ShortcutStoreWords.insert s r) = (inHeads s).set (idx a.head).val (used s+1) by simp [Engine.Library.ShortcutStoreWords.insert,hr,inHeads,hh]]
    rw [Coordinates.vector_set h.inLength]
    simp [Arc.endpoint,idx.injective.eq_iff,endpointHead,inHead,Coordinates.vector]

-- Sketch: Both physical degree increments are coordinate
-- replacements at the embedded tail and head. No assumption
-- of distinct endpoints is required.
theorem incDeg_eq {D : Nat} {idx : V ↪ Fin k} {r : Record} {a : Arc V} {s : Store} {t : ArcStore V}
    (h : Rep D idx s t) (ha : ArcRep D idx r a) (v : V) :
    Coordinates.read (incDeg (degrees s) r) (idx v).val = ArcStore.incDegree t.degrees a v := by
  unfold incDeg ArcStore.incDegree
  rw [ha.1,ha.2.1]
  let ds := (degrees s).set (idx a.tail).val (Coordinates.read (degrees s) (idx a.tail).val+1)
  have hds : ds.length = k := by simp [ds,h.degreeLength]
  have hd (w : V) : Coordinates.vector k ds (idx w) = Function.update t.degrees a.tail (t.degrees a.tail+1) w := by
    unfold ds
    rw [Coordinates.vector_set h.degreeLength]
    change (if idx w = idx a.tail then Coordinates.read (degrees s) (idx a.tail).val+1 else Coordinates.read (degrees s) (idx w).val) = _
    rw [show Coordinates.read (degrees s) (idx a.tail).val = t.degrees a.tail from h.deg _,show Coordinates.read (degrees s) (idx w).val = t.degrees w from h.deg _]
    simp [Function.update_apply,idx.injective.eq_iff]
  change Coordinates.vector k (ds.set (idx a.head).val (Coordinates.vector k ds (idx a.head)+1)) (idx v) = _
  rw [Coordinates.vector_set hds,hd,hd]
  simp [Function.update_apply,idx.injective.eq_iff]

-- Sketch: Old slots and their immutable links survive.
-- The new handle prepends one pointer to each corresponding
-- stack, and the two incremented degree cells match the
-- logical insertion.
theorem insert_rep {D : Nat} {idx : V ↪ Fin k} {r : Record} {a : Arc V} {s : Store} {t : ArcStore V}
    (h : Rep D idx s t) (ha : ArcRep D idx r a) (hr : used s < (slots s).length) :
    Rep D idx (Engine.Library.ShortcutStoreWords.insert s r) (t.insert a) := by
  have hu : used (Engine.Library.ShortcutStoreWords.insert s r) = used s+1 := by unfold Engine.Library.ShortcutStoreWords.insert; rw [if_pos hr]; rfl
  have hnew := insert_new s r hr
  have hlen := insert_lengths s r
  have hnext (dir : Bool) (i : Nat) (hi : i < used s) : next (Engine.Library.ShortcutStoreWords.insert s r) dir (i+1) = next s dir (i+1) := by
    unfold next; rw [insert_old s r hr hi]
  refine ⟨?_,?_,hlen.2.1.trans h.inLength,hlen.2.2.1.trans h.outLength,hlen.2.2.2.trans h.degreeLength,?_,?_,?_⟩
  · rw [hu,h.cursor]; rfl
  · rw [hu,hlen.1]; omega
  · intro i hi
    rw [hu] at hi
    by_cases he : i = used s
    · subst i
      rw [hnew,h.cursor]
      change SlotRep D idx _ ((t.slots.insert a).get t.slots.next)
      rw [t.slots.get_insert_self]
      exact ⟨rfl,ha⟩
    · have hi' : i < used s := by omega
      rw [insert_old s r hr hi']
      change SlotRep D idx (slot s (i+1)) ((t.slots.insert a).get i)
      rw [t.slots.get_insert_old a (h.cursor ▸ hi')]
      exact h.records i hi'
  · intro dir v
    rw [insert_head h ha hr]
    change Chain (Engine.Library.ShortcutStoreWords.insert s r) dir _ (Function.update (t.adj dir) (a.endpoint dir) (t.slots.next::t.adj dir (a.endpoint dir)) v)
    by_cases hv : v = a.endpoint dir
    · subst v
      rw [if_pos rfl,Function.update_self,← h.cursor]
      refine .cons (used s) _ (by omega) ?_
      have hh : next (Engine.Library.ShortcutStoreWords.insert s r) dir (used s+1) = endpointHead s dir (idx (a.endpoint dir)).val := by
        unfold next; rw [hnew]
        cases dir <;> simp [Arc.endpoint,endpointHead,ha.1,ha.2.1]
      rw [hh]
      exact (h.adj dir _).transport (by omega) (hnext dir)
    · rw [if_neg hv,Function.update_of_ne hv]
      exact (h.adj dir _).transport (by omega) (hnext dir)
  · intro v
    change Coordinates.read (degrees (Engine.Library.ShortcutStoreWords.insert s r)) (idx v).val = ArcStore.incDegree t.degrees a v
    rw [show degrees (Engine.Library.ShortcutStoreWords.insert s r) = incDeg (degrees s) r by simp [Engine.Library.ShortcutStoreWords.insert,hr,degrees]]
    exact incDeg_eq h ha v

end BlockFlow.Impl.Shortcut.StoreWords
