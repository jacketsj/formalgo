import Engine.Selection
import Mathlib.Data.Nat.Basic

namespace Engine.Priority

universe u

/-- An executable priority queue with a multiset interpretation. Minimum keys
may tie. A successful pop removes exactly one occurrence of its result. -/
structure Queue (A : Type u) (key : A → ℕ) where
  Rep : Type u
  empty : Rep
  push : A → Rep → Rep
  pop : Rep → Option (A × Rep)
  contents : Rep → List A
  Valid : Rep → Prop
  empty_valid : Valid empty
  empty_contents : contents empty = []
  push_spec : ∀ {q} (x : A), Valid q →
    Valid (push x q) ∧ List.Perm (contents (push x q)) (x :: contents q)
  pop_none : ∀ {q}, Valid q → pop q = none → contents q = []
  pop_some : ∀ {q x r}, Valid q → pop q = some (x, r) →
    Valid r ∧ List.Perm (contents q) (x :: contents r) ∧
      (∀ y ∈ contents q, key x ≤ key y)

namespace Queue

variable {A : Type u} {key : A → ℕ} (Q : Queue A key)

def pushAll : List A → Q.Rep → Q.Rep
  | [], q => q
  | x :: xs, q => Q.push x (pushAll xs q)

theorem pushAll_spec (xs : List A) {q : Q.Rep} (hq : Q.Valid q) :
    Q.Valid (Q.pushAll xs q) ∧ (Q.contents (Q.pushAll xs q)).Perm (xs ++ Q.contents q) := by
  induction xs with
  | nil => exact ⟨hq, .refl _⟩
  | cons x xs ih =>
    obtain ⟨hv, hp⟩ := Q.push_spec x ih.1
    exact ⟨hv, hp.trans (ih.2.cons x)⟩

/-- The batch performs one push per input item and preserves all occurrences. -/
theorem length_pushAll (xs : List A) {q : Q.Rep} (hq : Q.Valid q) :
    (Q.contents (Q.pushAll xs q)).length = xs.length + (Q.contents q).length := by
  simpa using (Q.pushAll_spec xs hq).2.length_eq

def list (key : A → ℕ) [DecidableEq A] : Queue A key where
  Rep := List A
  empty := []
  push := List.cons
  pop := fun xs => (Engine.Selection.chooseMin key xs).map fun x => (x, xs.erase x)
  contents := id
  Valid := fun _ => True
  empty_valid := trivial
  empty_contents := rfl
  push_spec := fun _ _ => ⟨trivial, .refl _⟩
  pop_none := by
    intro xs _ h
    apply (Engine.Selection.chooseMin_eq_none key xs).mp
    cases hm : Engine.Selection.chooseMin key xs with
    | none => rfl
    | some x => simp [hm] at h
  pop_some := by
    intro xs x rest _ h
    cases hm : Engine.Selection.chooseMin key xs with
    | none => simp [hm] at h
    | some y =>
      simp [hm] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨mem, minimal⟩ := Engine.Selection.chooseMin_spec key hm
      exact ⟨trivial, List.perm_cons_erase mem, minimal⟩

end Queue

end Engine.Priority
