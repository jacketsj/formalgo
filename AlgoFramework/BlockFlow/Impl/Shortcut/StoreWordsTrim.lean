import BlockFlow.Impl.Shortcut.StoreWordsRep

/-! Traversing one stale stack head follows its immutable
link. No degree or slot write occurs, so every other stack
and the full logical record table stay represented. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

def skip (s : Store) (dir : Bool) (v : Nat) : Store := if dir then skipIn s v else skipOut s v

-- Sketch: The unmodified row table and occupied cursor
-- imply that every immutable chain link is unchanged.
theorem skip_slot (s : Store) (dir : Bool) (v h : Nat) : slot (skip s dir v) h = slot s h := by
  cases dir <;> rfl

theorem skip_used (s : Store) (dir : Bool) (v : Nat) : used (skip s dir v) = used s := by cases dir <;> rfl

-- Sketch: Exactly one direction/vertex head is replaced
-- by the corresponding link of its previous head.
theorem skip_head {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V}
    (h : Rep D idx s t) (dir dir' : Bool) (v w : V) :
    endpointHead (skip s dir (idx v).val) dir' (idx w).val =
      if dir' = dir ∧ w = v then next s dir (endpointHead s dir (idx v).val) else endpointHead s dir' (idx w).val := by
  cases dir <;> cases dir' <;> simp only [skip,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,endpointHead,next,false_and,true_and] <;> try rfl
  · change Coordinates.vector k ((outHeads s).set (idx v).val (slot s (outHead s (idx v).val)).2.2.2) (idx w) = _
    rw [Coordinates.vector_set h.outLength]
    simp [idx.injective.eq_iff,Coordinates.vector,outHead]
  · change Coordinates.vector k ((inHeads s).set (idx v).val (slot s (inHead s (idx v).val)).2.2.1) (idx w) = _
    rw [Coordinates.vector_set h.inLength]
    simp [idx.injective.eq_iff,Coordinates.vector,inHead]

-- Sketch: In the selected direction the represented
-- chain's tail starts at the old head's immutable link.
-- Every other chain is transported without changing links.
theorem skip_rep {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V}
    (h : Rep D idx s t) (dir : Bool) (v : V) {i : Nat} {xs : List Nat} (he : t.adj dir v = i::xs) :
    Rep D idx (skip s dir (idx v).val) (t.replaceAdj dir v xs) := by
  let s' := skip s dir (idx v).val
  have hu : used s' = used s := skip_used _ _ _
  have hslot (j : Nat) : slot s' j = slot s j := skip_slot _ _ _ _
  have hnext (d : Bool) (j : Nat) (_ : j < used s) : next s' d (j+1) = next s d (j+1) := by unfold next; rw [hslot]
  have hl : (slots s').length = (slots s).length ∧ (inHeads s').length = (inHeads s).length ∧
      (outHeads s').length = (outHeads s).length ∧ (degrees s').length = (degrees s).length := by
    cases dir <;> simp [s',skip,skipIn,skipOut,slots,inHeads,outHeads,degrees]
  refine ⟨hu.trans h.cursor,?_,hl.2.1.trans h.inLength,hl.2.2.1.trans h.outLength,hl.2.2.2.trans h.degreeLength,?_,?_,?_⟩
  · rw [hu,hl.1]; exact h.room
  · intro j hj; rw [hslot]; exact h.records j (hu ▸ hj)
  · intro d w
    change Chain s' d (endpointHead s' d (idx w).val) ((t.replaceAdj dir v xs).adj d w)
    rw [skip_head h]
    by_cases hw : d = dir ∧ w = v
    · obtain ⟨rfl,rfl⟩ := hw
      rw [if_pos ⟨rfl,rfl⟩]
      have hc := h.adj d w
      rw [he] at hc
      have hh : endpointHead s d (idx w).val = i+1 := hc.head_eq
      rw [hh] at hc ⊢
      cases hc with
      | cons _ _ hi htail =>
        rw [ArcStore.replaceAdj_here]
        exact htail.transport hu.ge (hnext d)
    · rw [if_neg hw,ArcStore.replaceAdj_other]
      · exact (h.adj d w).transport hu.ge (hnext d)
      · exact not_and_or.mp hw
  · intro w
    change Engine.Library.ShortcutStoreWords.degree s' (idx w).val = t.degrees w
    cases dir <;> exact h.deg w

end BlockFlow.Impl.Shortcut.StoreWords
