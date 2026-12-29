import Mathlib.Logic.Function.Basic

/-! Pure assertions about partial mathematical maps and their list of
optional representatives. -/

namespace Engine.PartialMap
variable {K V : Type*}

def Extends (old new : K → Option V) : Prop :=
  ∀ ⦃k v⦄, old k = some v → new k = some v

def Fresh (old new : K → Option V) (k : K) (v : V) : Prop :=
  old k = none ∧ new k = some v

def Sound (R : K → V → Prop) (m : K → Option V) : Prop :=
  ∀ ⦃k v⦄, m k = some v → R k v

variable {old new other : K → Option V} {R : K → V → Prop}

namespace Extends

theorem refl (m : K → Option V) : Extends m m := fun _ _ h => h

theorem trans (h : Extends old new) (next : Extends new other) : Extends old other :=
  fun _ _ hv => next (h hv)

/-- An extension retains every previously present key. -/
theorem retains (h : Extends old new) {k : K} (present : old k ≠ none) : new k ≠ none := by
  cases he : old k with
  | none => exact False.elim (present he)
  | some v =>
    rw [h he]
    simp

theorem update_absent [DecidableEq K] (old : K → Option V) (k : K) (v : V)
    (absent : old k = none) : Extends old (Function.update old k (some v)) := by
  intro j w hj
  by_cases he : j = k
  · subst j
    rw [absent] at hj
    contradiction
  · rwa [Function.update_of_ne he]

end Extends

namespace Fresh

theorem update_absent [DecidableEq K] (old : K → Option V) (k : K) (v : V)
    (absent : old k = none) : Fresh old (Function.update old k (some v)) k v :=
  ⟨absent, Function.update_self _ _ _⟩

end Fresh

namespace Sound

/-- Every newly asserted fact must be justified, even if it overwrites
an earlier value. Removing facts requires no extra proof. -/
theorem ofNew (h : Sound R old)
    (facts : ∀ ⦃k v⦄, new k = some v → old k ≠ some v → R k v) : Sound R new := by
  intro k v hv
  by_cases he : old k = some v
  · exact h he
  · exact facts hv he

/-- If every new fact is unchanged or at a previously absent key,
checking soundness of the fresh facts suffices. Existing facts may
also be deleted. -/
theorem ofFresh (h : Sound R old) (fresh : ∀ ⦃k v⦄, Fresh old new k v → R k v)
    (origins : ∀ ⦃k v⦄, new k = some v → old k = some v ∨ old k = none) :
    Sound R new := by
  intro k v hv
  rcases origins hv with ho | ha
  · exact h ho
  · exact fresh ⟨ha, hv⟩

theorem update [DecidableEq K] (h : Sound R old) (k : K) (v : V) (related : R k v) :
    Sound R (Function.update old k (some v)) := by
  intro j w hw
  by_cases he : j = k
  · subst j
    rw [Function.update_self] at hw
    rwa [← Option.some.inj hw]
  · rw [Function.update_of_ne he] at hw
    exact h hw

end Sound

/-- Pointwise union, preferring the left map at overlapping keys. -/
def merge (left right : K → Option V) (k : K) : Option V :=
  (left k).or (right k)

@[simp] theorem merge_some_left {k : K} {v : V} (h : old k = some v) :
    merge old new k = some v := by simp [merge, h]

@[simp] theorem merge_none_left {k : K} (h : old k = none) :
    merge old new k = new k := by simp [merge, h]

theorem Extends.merge_left (old new : K → Option V) : Extends old (merge old new) :=
  fun _ _ h => merge_some_left h

theorem Extends.merge_right
    (compatible : ∀ ⦃k v w⦄, old k = some v → new k = some w → v = w) :
    Extends new (merge old new) := by
  intro k w hw
  cases he : old k with
  | none => simpa only [merge_none_left he] using hw
  | some v => rw [merge_some_left he, compatible he hw]

theorem Fresh.merge_right {k : K} {v : V}
    (absent : old k = none) (present : new k = some v) : Fresh old (merge old new) k v :=
  ⟨absent, (merge_none_left absent).trans present⟩

theorem Sound.merge (h : Sound R old) (next : Sound R new) : Sound R (merge old new) := by
  intro k v hv
  cases he : old k with
  | none =>
    rw [merge_none_left he] at hv
    exact next hv
  | some w =>
    rw [merge_some_left he] at hv
    exact h (he.trans hv)

/-- A list of optional values gives a total partial map, with all
out-of-range indices absent. -/
def cells (xs : List (Option V)) (i : Nat) : Option V :=
  (xs[i]?).getD none

@[simp] theorem cells_nil (i : Nat) : cells ([] : List (Option V)) i = none := by
  simp [cells]

/-- A constant table read with that same fallback is independent of
the address, even when the caller has already unfolded its view. -/
@[simp] theorem lookup_replicate {α : Type*} (n i : Nat) (a : α) :
    ((List.replicate n a)[i]?).getD a = a := by
  rw [List.getElem?_replicate]
  split <;> rfl

@[simp] theorem cells_replicate_none (n i : Nat) :
    cells (List.replicate n (none : Option V)) i = none := by
  exact lookup_replicate n i none

@[simp] theorem cells_set_self (xs : List (Option V)) {i : Nat} (v : Option V)
    (hi : i < xs.length) : cells (xs.set i v) i = v := by
  simp [cells, hi]

@[simp] theorem cells_set_ne (xs : List (Option V)) {i j : Nat} (v : Option V)
    (h : i ≠ j) : cells (xs.set i v) j = cells xs j := by
  simp [cells, h]

@[simp] theorem cells_set_outside (xs : List (Option V)) {i : Nat} (v : Option V)
    (hi : xs.length ≤ i) (j : Nat) : cells (xs.set i v) j = cells xs j := by
  rw [List.set_eq_of_length_le hi]

theorem cells_set_update (xs : List (Option V)) (i : Nat) (v : Option V)
    (hi : i < xs.length) : cells (xs.set i v) = Function.update (cells xs) i v := by
  funext j
  by_cases he : j = i
  · subst j
    rw [cells_set_self _ _ hi, Function.update_self]
  · rw [cells_set_ne _ _ (Ne.symm he), Function.update_of_ne he]

theorem cells_extends_set (xs : List (Option V)) (i : Nat) (v : V)
    (hi : i < xs.length) (absent : cells xs i = none) :
    Extends (cells xs) (cells (xs.set i (some v))) := by
  rw [cells_set_update _ _ _ hi]
  exact Extends.update_absent _ _ _ absent

theorem cells_fresh_set (xs : List (Option V)) (i : Nat) (v : V)
    (hi : i < xs.length) (absent : cells xs i = none) :
    Fresh (cells xs) (cells (xs.set i (some v))) i v :=
  ⟨absent, cells_set_self _ _ hi⟩

end Engine.PartialMap
