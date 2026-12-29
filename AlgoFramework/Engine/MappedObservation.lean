import Engine.SegmentView

/-! Push point observations through mapped lists. A caller can change the
type of elements without forcing a second copy of a whole table. -/

namespace Engine.Observation

variable {A B : Type}

theorem row_map (rows : List (List A)) (f : A → B) (i : Nat) :
    ((rows.map fun xs => xs.map f)[i]?).getD [] = ((rows[i]?).getD []).map f := by
  rw [List.getElem?_map]
  cases rows[i]? <;> rfl

theorem flat_length (rows : List (List A)) (f : A → B) :
    (rows.map fun xs => xs.map f).flatten.length = rows.flatten.length := by
  rw [← List.map_flatten, List.length_map]

theorem mapped_value [Inhabited A] (xs : List A) (f : A → Option B) (i : Nat)
    (fallback : Option B) :
    ((xs.map f)[i]?).getD fallback =
      if i < xs.length then f (xs.getD i default) else fallback := by
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  split
  next h => rw [List.getElem?_eq_getElem h]; rfl
  next h => rw [List.getElem?_eq_none (by omega)]; rfl

theorem mapped_default [Inhabited A] (a : Option A) (f : A → B) (fallback : B) :
    (a.map f).getD fallback = if a.isSome then f (a.getD default) else fallback := by
  cases a <;> rfl

theorem collect [Inhabited B] (xs : List A) (f : A → Option B) :
    xs.filterMap f = xs.reverse.foldl (fun ys x =>
      if (f x).isSome then (f x).getD default :: ys else ys) [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_append, ← ih, List.filterMap_cons,
      List.foldl_cons, List.foldl_nil]
    cases f x <;> rfl

end Engine.Observation
