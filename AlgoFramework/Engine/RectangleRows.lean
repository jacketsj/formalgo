import Engine.Rectangle

/-! A row can be described as an ordinary function of its source record
and a column. Indexing the result commutes with any change of representation
of the records. The mathematical view carries the dimensions explicitly. -/

namespace Engine.Rectangle

variable {α β γ : Type*}

/-- Interpret stored entries as a function on two finite index types. -/
@[elab_without_expected_type]
def matrix [Inhabited β] (m n : Nat) (xs : List β) (i : Fin m) (j : Fin n) : β :=
  read n xs i.val j.val

@[simp] theorem matrix_tabulate [Inhabited β] (m n : Nat) (f : Nat → Nat → β)
    (i : Fin m) (j : Fin n) :
    matrix m n (tabulate m n f) i j = f i.val j.val :=
  read_tabulate f i.isLt j.isLt

/-- Produce a rectangular table with one row per record. -/
def rows [Inhabited α] (n : Nat) (xs : List α) (f : α → Nat → β) : List β :=
  tabulate xs.length n (fun i => f ((xs[i]?).getD default))

variable [Inhabited α] {n i j : Nat} {xs : List α}

@[simp] theorem length_rows (n : Nat) (xs : List α) (f : α → Nat → β) :
    (rows n xs f).length = xs.length * n :=
  length_tabulate _ _ _

variable [Inhabited β]

@[simp] theorem read_rows (f : α → Nat → β) (hi : i < xs.length) (hj : j < n) :
    read n (rows n xs f) i j = f ((xs[i]?).getD default) j :=
  read_tabulate _ hi hj

/-- The caller may use any default for a valid index. -/
theorem read_rows_map {ys : List γ} (g : γ → α) (f : α → Nat → β)
    (a : γ) (hi : i < ys.length) (hj : j < n) :
    read n (rows n (ys.map g) f) i j = f (g ((ys[i]?).getD a)) j := by
  rw [read_rows f (by simpa using hi) hj, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

@[simp] theorem matrix_rows (f : α → Nat → β) (i : Fin xs.length) (j : Fin n) :
    matrix xs.length n (rows n xs f) i j = f xs[i.val] j.val := by
  simp [matrix, i.isLt, j.isLt]

@[simp] theorem matrix_rows_map {ys : List γ} (g : γ → α) (f : α → Nat → β)
    (i : Fin ys.length) (j : Fin n) :
    matrix ys.length n (rows n (ys.map g) f) i j = f (g ys[i.val]) j.val := by
  simp [matrix, i.isLt, j.isLt]

/-- Certify every coordinate and the exact output length together. -/
def Maps (n : Nat) (xs : List α) (f : α → Nat → β) (ys : List β) : Prop :=
  ys.length = xs.length * n ∧
  ∀ i < xs.length, ∀ j < n, read n ys i j = f ((xs[i]?).getD default) j

theorem maps_rows (n : Nat) (xs : List α) (f : α → Nat → β) :
    Maps n xs f (rows n xs f) :=
  ⟨length_rows _ _ _, fun _ hi _ hj => read_rows _ hi hj⟩

/-- Transfer a pointwise output specification across an input conversion. -/
theorem Maps.read_map {ys : List γ} {g : γ → α} {f : α → Nat → β} {out : List β}
    (h : Maps n (ys.map g) f out) (a : γ) (hi : i < ys.length) (hj : j < n) :
    read n out i j = f (g ((ys[i]?).getD a)) j := by
  rw [h.2 i (by simpa using hi) j hj, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

end Engine.Rectangle
