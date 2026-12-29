import Engine.IndexFold
import Engine.RectangleRows
import Engine.Coordinates

/-! Index reductions can be interpreted directly on finite mathematical
vectors. Natural coordinate operations retain a simple first-order form. -/

namespace Engine.IndexFold

open scoped BigOperators

variable {n : Nat}

/-- The index of a minimum, packaged with its finite bound. -/
def minimumIndex (f : Nat → Nat) (hn : 0 < n) : Fin n := ⟨least n f, least_lt f hn⟩

/-- The index of a maximum, packaged with its finite bound. -/
def maximumIndex (f : Nat → Nat) (hn : 0 < n) : Fin n := ⟨greatest n f, greatest_lt f hn⟩

@[simp] theorem minimumIndex_val (f : Nat → Nat) (hn : 0 < n) :
    (minimumIndex f hn).val = least n f := rfl

@[simp] theorem maximumIndex_val (f : Nat → Nat) (hn : 0 < n) :
    (maximumIndex f hn).val = greatest n f := rfl

/-- Transport minimality to any agreeing finite coordinate function. -/
theorem minimumIndex_le (f : Nat → Nat) (hn : 0 < n) {g : Fin n → Nat}
    (agree : ∀ j : Fin n, f j.val = g j) (j : Fin n) : g (minimumIndex f hn) ≤ g j := by
  rw [← agree (minimumIndex f hn), ← agree j, minimumIndex_val]
  exact least_le f j.isLt

/-- Transport maximality to any agreeing finite coordinate function. -/
theorem le_maximumIndex (f : Nat → Nat) (hn : 0 < n) {g : Fin n → Nat}
    (agree : ∀ j : Fin n, f j.val = g j) (j : Fin n) : g j ≤ g (maximumIndex f hn) := by
  rw [← agree j, ← agree (maximumIndex f hn), maximumIndex_val]
  exact le_greatest f j.isLt

/-- Transport the sum through pointwise agreement on valid indices. -/
theorem sum_eq {f : Nat → Nat} {g : Fin n → Nat} (agree : ∀ j : Fin n, f j.val = g j) :
    sum n f = ∑ j, g j := by
  rw [sum_fin]
  exact Finset.sum_congr rfl (fun j _ => agree j)

end Engine.IndexFold

namespace Engine.Coordinates

variable {α : Type} [Inhabited α] {n : Nat}

/-- An indexed read at a finite index is its vector coordinate. -/
theorem read_val (xs : List α) (i : Fin n) : read xs i.val = vector n xs i := rfl

/-- Increment one natural coordinate, retaining the original list length. -/
def increment (xs : List Nat) (i : Nat) : List Nat := xs.set i (read xs i + 1)

@[simp] theorem length_increment (xs : List Nat) (i : Nat) :
    (increment xs i).length = xs.length := List.length_set

/-- Exactly the specified finite coordinate acquires one additional unit. -/
theorem vector_increment {xs : List Nat} (h : xs.length = n) (i j : Fin n) :
    vector n (increment xs i.val) j = vector n xs j + if i = j then 1 else 0 := by
  rw [increment, vector_set h]
  by_cases hi : i = j
  · subst j
    simp [read_val]
  · simp [hi, Ne.symm hi]

end Engine.Coordinates

namespace Engine.Rectangle

variable {α : Type} [Inhabited α] {m n : Nat}

/-- Read a rectangular table at two finite indices through its matrix view. -/
theorem read_val (xs : List α) (i : Fin m) (j : Fin n) :
    read n xs i.val j.val = matrix m n xs i j := rfl

end Engine.Rectangle
