import Mathlib.Data.List.Basic

/-! Dense rectangular mathematical tables in row-major order. Reading
and updating a coordinate require only its linearized index. -/

namespace Engine.Rectangle

variable {α β : Type*}

/-- Tabulate a rectangular grid in row-major order. -/
def tabulate (m n : Nat) (f : Nat → Nat → α) : List α :=
  (List.range m).flatMap fun i => (List.range n).map (f i)

@[simp] theorem tabulate_zero (n : Nat) (f : Nat → Nat → α) : tabulate 0 n f = [] := rfl

theorem tabulate_succ (m n : Nat) (f : Nat → Nat → α) :
    tabulate (m + 1) n f = tabulate m n f ++ (List.range n).map (f m) := by
  simp [tabulate, List.range_succ, List.flatMap_append]

@[simp] theorem length_tabulate (m n : Nat) (f : Nat → Nat → α) :
    (tabulate m n f).length = m * n := by
  induction m with
  | zero => simp
  | succ m ih => rw [tabulate_succ]; simp [ih, Nat.succ_mul]

/-- The linearized index of a valid coordinate lies within the rectangle. -/
theorem index_lt {m n i j : Nat} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

@[simp] theorem getElem?_tabulate {m n i j : Nat} (f : Nat → Nat → α)
    (hi : i < m) (hj : j < n) : (tabulate m n f)[i * n + j]? = some (f i j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tabulate_succ]
    by_cases h : i < m
    · rw [List.getElem?_append_left (by simpa only [length_tabulate] using index_lt h hj)]
      exact ih h
    · have he : i = m := by omega
      subst i
      rw [List.getElem?_append_right (by simp only [length_tabulate]; omega)]
      have hj' : j < (List.range n).length := by simpa using hj
      simp [List.getElem?_eq_getElem hj']

/-- Total row-major lookup with the ordinary default for missing entries. -/
def read [Inhabited α] (n : Nat) (xs : List α) (i j : Nat) : α :=
  (xs[i * n + j]?).getD default

@[simp] theorem read_tabulate [Inhabited α] {m n i j : Nat} (f : Nat → Nat → α)
    (hi : i < m) (hj : j < n) : read n (tabulate m n f) i j = f i j := by
  simp [read, getElem?_tabulate f hi hj]

/-- Map a function pointwise across a tabulated rectangle. -/
theorem map_tabulate (m n : Nat) (f : Nat → Nat → α) (g : α → β) :
    (tabulate m n f).map g = tabulate m n (fun i j => g (f i j)) := by
  simp [tabulate, List.map_flatMap, List.map_map, Function.comp_def]

/-- Replace the value at a row-major coordinate. -/
def write (n : Nat) (xs : List α) (i j : Nat) (value : α) : List α :=
  xs.set (i * n + j) value

@[simp] theorem length_write (n : Nat) (xs : List α) (i j : Nat) (value : α) :
    (write n xs i j value).length = xs.length := by simp [write]

@[simp] theorem read_write_same [Inhabited α] {n i j : Nat} {xs : List α} (value : α)
    (h : i * n + j < xs.length) : read n (write n xs i j value) i j = value := by
  simp [read, write, h]

theorem read_write_other [Inhabited α] {n i j k l : Nat} (xs : List α) (value : α)
    (h : i * n + j ≠ k * n + l) : read n (write n xs i j value) k l = read n xs k l := by
  simp [read, write, h]

end Engine.Rectangle
