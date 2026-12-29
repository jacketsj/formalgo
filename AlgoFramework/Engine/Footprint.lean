import Mathlib.Data.Set.Insert

/-! Structural laws for local mutations of persistent lists. -/

namespace Engine

variable {A : Type*}

/-- The two lists have equal length and agree outside the specified indices. -/
structure ChangedOnly (before after : List A) (keys : Set Nat) : Prop where
  length : after.length = before.length
  same : ∀ i, i ∉ keys → after[i]? = before[i]?

namespace ChangedOnly

variable {before middle after : List A} {keys region : Set Nat}

/-- No store changes any index. -/
theorem refl (xs : List A) (keys : Set Nat) : ChangedOnly xs xs keys :=
  ⟨rfl, fun _ _ => rfl⟩

/-- A larger permitted region also contains all changes. -/
theorem mono (h : ChangedOnly before after keys) (sub : keys ⊆ region) :
    ChangedOnly before after region :=
  ⟨h.length, fun i hi => h.same i (fun hk => hi (sub hk))⟩

/-- Compose two mutations permitted within the same region. -/
theorem trans (h : ChangedOnly before middle keys) (h' : ChangedOnly middle after keys) :
    ChangedOnly before after keys :=
  ⟨h'.length.trans h.length, fun i hi => (h'.same i hi).trans (h.same i hi)⟩

/-- Compose mutations with separate permitted regions. -/
theorem union (h : ChangedOnly before middle keys) (h' : ChangedOnly middle after region) :
    ChangedOnly before after (keys ∪ region) :=
  (h.mono Set.subset_union_left).trans (h'.mono Set.subset_union_right)

/-- A store affects only its own index, including an out-of-bounds store. -/
theorem single (xs : List A) (i : Nat) (a : A) : ChangedOnly xs (xs.set i a) {i} := by
  refine ⟨List.length_set, fun j hj => ?_⟩
  exact List.getElem?_set_ne (fun he => hj (show j = i from he.symm))

/-- One more store inside the permitted region preserves the footprint. -/
theorem set (h : ChangedOnly before after keys) {i : Nat} (hi : i ∈ keys) (a : A) :
    ChangedOnly before (after.set i a) keys :=
  h.trans ((single after i a).mono (fun j hj => (show j = i from hj) ▸ hi))

/-- Mutations preserve every observation in a disjoint region. -/
theorem disjoint (h : ChangedOnly before after keys) (hd : Disjoint keys region) :
    ∀ i ∈ region, after[i]? = before[i]? :=
  fun i hi => h.same i (fun hk => Set.disjoint_left.mp hd hk hi)

end ChangedOnly

/-- Interpret a list of natural-number keys as a set of indices. -/
def indices (xs : List Nat) : Set Nat := {i | i ∈ xs}

@[simp] theorem mem_indices {xs : List Nat} {i : Nat} : i ∈ indices xs ↔ i ∈ xs := Iff.rfl

@[simp] theorem indices_nil : indices [] = ∅ := by
  ext i
  simp

@[simp] theorem indices_cons (i : Nat) (xs : List Nat) :
    indices (i :: xs) = insert i (indices xs) := by
  ext j
  change j ∈ i :: xs ↔ j = i ∨ j ∈ xs
  exact List.mem_cons

@[simp] theorem indices_append (xs ys : List Nat) :
    indices (xs ++ ys) = indices xs ∪ indices ys := by
  ext i
  exact List.mem_append

@[simp] theorem indices_reverse (xs : List Nat) : indices xs.reverse = indices xs := by
  ext i
  exact List.mem_reverse

end Engine
