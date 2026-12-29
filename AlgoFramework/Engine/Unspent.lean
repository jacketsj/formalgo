import Engine.PartialMap
import Engine.ListWork

/-! The unspent account includes the value of every item whose
corresponding optional cell is absent, including missing cells. -/
namespace Engine

variable {A V : Type*}

/-- Sum the values of items with no corresponding present cell. -/
def unspent (xs : List A) (value : A → Nat) (m : List (Option V)) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => (match PartialMap.cells m 0 with
      | none => value a
      | some _ => 0) + unspent rest value m.tail

@[simp] theorem unspent_blank (xs : List A) (value : A → Nat) (n : Nat) :
    unspent xs value (List.replicate n (none : Option V)) = (xs.map value).sum := by
  induction xs generalizing n with
  | nil => rfl
  | cons a rest ih =>
    cases n with
    | zero => simpa [unspent] using congrArg (value a + ·) (ih 0)
    | succ n => simp [unspent, List.replicate_succ, PartialMap.cells, ih]

/-- Filling a previously absent valid cell spends exactly its item's
value. If the item list has no corresponding index, the charge is zero. -/
theorem unspent_set (xs : List A) (value : A → Nat) (m : List (Option V)) (i : Nat)
    (v : V) (hi : i < m.length) (empty : PartialMap.cells m i = none) :
    unspent xs value m = ((xs[i]?).map value).getD 0 + unspent xs value (m.set i (some v)) := by
  induction xs generalizing m i with
  | nil => rfl
  | cons a rest ih =>
    cases m with
    | nil => simp at hi
    | cons old tail =>
      cases i with
      | zero =>
        change old = none at empty
        subst old
        simp [unspent, PartialMap.cells]
      | succ i =>
        have ht : i < tail.length := by simpa using hi
        have he : PartialMap.cells tail i = none := empty
        have paid := ih tail i ht he
        simp only [List.set_cons_succ, unspent, List.tail_cons, List.getElem?_cons_succ,
          PartialMap.cells, List.getElem?_cons_zero, Option.getD_some]
        omega

/-- When each item is a row, filling its cell releases its entire
original row length. -/
theorem unspent_row (xs : List (List A)) (m : List (Option V)) (i : Nat)
    (v : V) (hi : i < m.length) (empty : PartialMap.cells m i = none) :
    unspent xs List.length m = ((xs[i]?).getD []).length +
      unspent xs List.length (m.set i (some v)) := by
  have h := unspent_set xs List.length m i v hi empty
  cases he : xs[i]? <;> simpa only [he, Option.map_none, Option.map_some, Option.getD_none,
    Option.getD_some, List.length_nil] using h

@[simp] theorem unspent_rows_blank (xs : List (List A)) (n : Nat) :
    unspent xs List.length (List.replicate n (none : Option V)) = xs.flatten.length := by
  rw [unspent_blank, ListWork.flatten]

end Engine
