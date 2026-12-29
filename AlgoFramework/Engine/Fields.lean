import Engine.Rules

namespace Engine

/-- A fixed-width value stored in consecutive cells. -/
class Fields (S : Type) where
  width : ℕ
  zero : S
  load : ℕ → Cells → S
  store : ℕ → S → Cells → Cells
  empty (offset n : ℕ) : load offset (Cells.empty n) = zero
  size (offset : ℕ) (x : S) (s : Cells) : (store offset x s).size = s.size
  roundtrip (offset : ℕ) (x : S) (s : Cells) :
    offset + width ≤ s.size → load offset (store offset x s) = x
  outside (offset : ℕ) (x : S) (s : Cells) (i : ℕ) :
    i < offset ∨ offset + width ≤ i → (store offset x s).get i = s.get i
  load_congr (offset : ℕ) (s t : Cells) :
    (∀ i, offset ≤ i → i < offset + width → s.get i = t.get i) →
    load offset s = load offset t

instance natFields : Fields ℕ where
  width := 1
  zero := 0
  load offset s := s.get offset
  store offset x s := s.set offset x
  empty _ _ := rfl
  size _ _ _ := rfl
  roundtrip offset x s h := by
    have hi : offset < s.size := by
      change offset + 1 ≤ s.size at h
      omega
    simp [Cells.get_set, hi]
  outside offset x s i h := by
    change i < offset ∨ offset + 1 ≤ i at h
    have hi : i ≠ offset := by omega
    simp [Cells.get_set, hi]
  load_congr offset _ _ agree := agree offset (Nat.le_refl _) (Nat.lt_succ_self _)

instance prodFields {A B : Type} [Fields A] [Fields B] : Fields (A × B) where
  width := Fields.width (S := A) + Fields.width (S := B)
  zero := (Fields.zero, Fields.zero)
  load offset s :=
    (Fields.load offset s, Fields.load (offset + Fields.width (S := A)) s)
  store offset x s :=
    Fields.store (offset + Fields.width (S := A)) x.2 (Fields.store offset x.1 s)
  empty offset n := by rw [Fields.empty (S := A), Fields.empty (S := B)]
  size offset x s := by rw [Fields.size, Fields.size]
  roundtrip offset x s h := by
    change offset + (Fields.width (S := A) + Fields.width (S := B)) ≤ s.size at h
    let right := offset + Fields.width (S := A)
    let leftStored := Fields.store offset x.1 s
    have leftFits : offset + Fields.width (S := A) ≤ s.size := by omega
    have rightFits : right + Fields.width (S := B) ≤ leftStored.size := by
      dsimp [leftStored]
      rw [Fields.size]
      dsimp [right]
      omega
    have leftLoad :
        Fields.load (S := A) offset (Fields.store right x.2 leftStored) =
          Fields.load offset leftStored := by
      apply Fields.load_congr
      intro i _ hi
      exact Fields.outside right x.2 leftStored i (Or.inl hi)
    change (Fields.load offset (Fields.store right x.2 leftStored),
      Fields.load right (Fields.store right x.2 leftStored)) = x
    rw [leftLoad, Fields.roundtrip right x.2 leftStored rightFits,
      Fields.roundtrip offset x.1 s leftFits]
  outside offset x s i h := by
    change i < offset ∨ offset + (Fields.width (S := A) + Fields.width (S := B)) ≤ i at h
    rw [Fields.outside (S := B), Fields.outside (S := A)]
    all_goals omega
  load_congr offset s t agree := by
    change (∀ i, offset ≤ i → i < offset + (Fields.width (S := A) + Fields.width (S := B)) →
      s.get i = t.get i) at agree
    congr 1
    · apply Fields.load_congr
      intro i hlo hhi
      exact agree i hlo (by omega)
    · apply Fields.load_congr
      intro i hlo hhi
      exact agree i (by omega) (by omega)

end Engine
