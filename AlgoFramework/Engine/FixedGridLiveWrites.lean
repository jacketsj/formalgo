import Engine.FixedGridCoordinateBounds
import Engine.NaturalMassTreeBounds

/-!
# Additive bounds for retained cache, norm and heap words

A point write changes the coordinate and cached payload directly.
The norm gains at most the new absolute numerator, and the top
heap gains at most the two new column leaf weights. The result
also accounts for a sequence of supported writes, including on
malformed input where some keys repeat or are outside the arrays.
-/

namespace Engine.FixedGrid.Storage

structure LiveWithin (P A L H : Nat) (s : Mutable) : Prop where
  coordinates : CoordinatesWithin P s.1
  cache : ∀ z ∈ s.1.2.1, magnitude z.2.1 ≤ A ∧ z.2.2 ≤ A
  norm : s.1.2.2 ≤ L
  heap : ∀ w ∈ s.2, w ≤ H

theorem LiveWithin.widen {P A L H P' A' L' H' : Nat} {s : Mutable}
    (h : LiveWithin P A L H s) (hp : P ≤ P') (ha : A ≤ A') (hl : L ≤ L') (hh : H ≤ H') :
    LiveWithin P' A' L' H' s :=
  ⟨⟨fun r hr => (h.coordinates.primal r hr).trans hp,fun z hz => (h.coordinates.price z hz).trans hp⟩,
    fun z hz => ⟨(h.cache z hz).1.trans ha,(h.cache z hz).2.trans ha⟩,
    h.norm.trans hl,fun w hw => (h.heap w hw).trans hh⟩

theorem LiveWithin.readCache {P A L H : Nat} {s : Mutable} (h : LiveWithin P A L H s) (j : Nat) :
    magnitude (Storage.read s.1.2.1 j).2.1 ≤ A ∧ (Storage.read s.1.2.1 j).2.2 ≤ A := by
  unfold Storage.read Coordinates.read
  by_cases hj : j < s.1.2.1.length
  · rw [List.getElem?_eq_getElem hj]
    exact h.cache _ (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega : s.1.2.1.length ≤ j)]
    change 0 ≤ A ∧ 0 ≤ A
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩

private theorem absNumerator_le (p : Parts) : absNumerator p ≤ magnitude p :=
  normalize_magnitude _

/-- One column transaction, with its emitted record's cache and
leaf bounds supplied by the finite arithmetic. -/
theorem LiveWithin.applyPrice {P A L H W : Nat} {s : Mutable}
    (h : LiveWithin P A L H s) (a : Shape) {u : Updates.ColumnUpdate}
    (hp : magnitude u.2.1 ≤ P)
    (hc : magnitude u.2.2.1.1 ≤ A ∧ u.2.2.1.2 ≤ A)
    (hw : u.2.2.2.1 ≤ W ∧ u.2.2.2.2 ≤ W) :
    LiveWithin P A (L+P) (H+2*W) (Storage.applyPrice a s u) := by
  refine ⟨h.coordinates.setColumn hp, ?_, ?_, ?_⟩
  · change ∀ z∈(setColumn s.1 u).2.1, magnitude z.2.1 ≤ A ∧ z.2.2 ≤ A
    unfold setColumn setColumnState
    split
    · intro z hz
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hz
      rw [List.getElem_set] at he
      split at he
      · rw [← he]
        exact hc
      · exact h.cache _ (he ▸ List.getElem_mem _)
    · exact h.cache
  · change (setColumn s.1 u).2.2 ≤ L+P
    unfold setColumn setColumnState
    split
    · have hm := (absNumerator_le u.2.1).trans hp
      have hnorm := h.norm
      dsimp only
      omega
    · exact h.norm.trans (Nat.le_add_right _ _)
  · change ∀ v∈writeLeaf a (writeLeaf a s.2 u.1 u.2.2.2.1)
        (a.1+a.2.1+u.1) u.2.2.2.2, v ≤ H+2*W
    have hfirst := Engine.NaturalMassTree.replace_word_le
      (a.2.2.1,a.2.2.2,s.2,u.1,u.2.2.2.1) h.heap
    have hsecond := Engine.NaturalMassTree.replace_word_le
      (a.2.2.1,a.2.2.2,writeLeaf a s.2 u.1 u.2.2.2.1,a.1+a.2.1+u.1,u.2.2.2.2) hfirst
    change ∀ v∈writeLeaf a (writeLeaf a s.2 u.1 u.2.2.2.1)
      (a.1+a.2.1+u.1) u.2.2.2.2, v ≤ H+u.2.2.2.1+u.2.2.2.2 at hsecond
    exact fun v hv => (hsecond v hv).trans (by omega)

theorem LiveWithin.blockStart {P A L H W : Nat} {x : BlockWrite}
    (h : LiveWithin P A L H x.2.2.2.2)
    (hp : magnitude x.2.2.2.1.1 ≤ P) (hw : x.2.2.2.1.2.2 ≤ W) :
    LiveWithin P A (L+P) (H+W) (Storage.blockStart x) := by
  refine ⟨h.coordinates.setPrimal _ hp,?_,?_,?_⟩
  · unfold Storage.blockStart setPrimal
    split <;> exact h.cache
  · change (setPrimal x.2.2.2.2.1 x.2.1 x.2.2.2.1.1).2.2 ≤ L+P
    unfold setPrimal
    split
    · dsimp only
      have hnew := (absNumerator_le x.2.2.2.1.1).trans hp
      have hnorm := h.norm
      change x.2.2.2.2.1.2.2 ≤ L at hnorm
      omega
    · exact h.norm.trans (Nat.le_add_right _ _)
  · intro v hv
    have hb := Engine.NaturalMassTree.replace_word_le
      (x.1.2.2.1,x.1.2.2.2,x.2.2.2.2.2,x.1.1+x.2.2.1,x.2.2.2.1.2.2) h.heap
    change ∀ v∈(Storage.blockStart x).2, v ≤ H+x.2.2.2.1.2.2 at hb
    exact (hb v hv).trans (by omega)

private theorem fold_price_bound {P A W : Nat} (a : Shape) (us : List Updates.ColumnUpdate)
    (hu : ∀ u ∈ us, magnitude u.2.1 ≤ P ∧
      magnitude u.2.2.1.1 ≤ A ∧ u.2.2.1.2 ≤ A ∧ u.2.2.2.1 ≤ W ∧ u.2.2.2.2 ≤ W)
    {s : Mutable} {L H : Nat} (h : LiveWithin P A L H s) :
    LiveWithin P A (L+us.length*P) (H+us.length*(2*W)) (us.foldl (applyPrice a) s) := by
  induction us generalizing s L H with
  | nil => simpa using h
  | cons u us ih =>
    have he := hu u (by simp)
    have hstep := h.applyPrice a he.1 ⟨he.2.1,he.2.2.1⟩ he.2.2.2
    have ht := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)) hstep
    simpa only [List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using ht

/-- Maximum work on live words of a block scatter, as a function of
the number of emitted column records. -/
theorem LiveWithin.applyBlock {P A L H W : Nat} {x : BlockWrite}
    (h : LiveWithin P A L H x.2.2.2.2)
    (hr : magnitude x.2.2.2.1.1 ≤ P) (hw : x.2.2.2.1.2.2 ≤ W)
    (hu : ∀ u ∈ x.2.2.2.1.2.1, magnitude u.2.1 ≤ P ∧
      magnitude u.2.2.1.1 ≤ A ∧ u.2.2.1.2 ≤ A ∧ u.2.2.2.1 ≤ W ∧ u.2.2.2.2 ≤ W) :
    LiveWithin P A (L+(x.2.2.2.1.2.1.length+1)*P)
      (H+(2*x.2.2.2.1.2.1.length+1)*W) (Storage.applyBlock x) := by
  have hb := h.blockStart hr hw
  have hf := fold_price_bound x.1 x.2.2.2.1.2.1 hu hb
  have eL : L+(x.2.2.2.1.2.1.length+1)*P =
      L+P+x.2.2.2.1.2.1.length*P := by ring
  have eH : H+(2*x.2.2.2.1.2.1.length+1)*W =
      H+W+x.2.2.2.1.2.1.length*(2*W) := by ring
  rw [eL,eH]
  exact hf

end Engine.FixedGrid.Storage
