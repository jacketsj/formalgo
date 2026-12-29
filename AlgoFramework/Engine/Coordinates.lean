import Engine.CellView

/-! Coordinates interpret a list as a mathematical function on a finite
index type. Tabulation and replacement expose the corresponding pointwise
operations without changing the length of an existing vector. -/

namespace Engine.Coordinates

variable {α : Type}

/-- Total lookup with the ordinary default value. -/
def read [Inhabited α] (xs : List α) (i : Nat) : α := (xs[i]?).getD default

/-- Interpret a list on a specified finite index set. -/
@[elab_without_expected_type]
def vector [Inhabited α] (n : Nat) (xs : List α) (i : Fin n) : α := read xs i.val

/-- Tabulate the values at the first `n` natural indices. -/
def tabulate (n : Nat) (f : Nat → α) : List α := (List.range n).map f

/-- Replace every coordinate while retaining the original length. -/
def replace (xs : List α) (f : Nat → α) : List α := tabulate xs.length f

@[simp] theorem length_tabulate (n : Nat) (f : Nat → α) : (tabulate n f).length = n := by
  simp [tabulate]

@[simp] theorem length_replace (xs : List α) (f : Nat → α) :
    (replace xs f).length = xs.length := length_tabulate _ _

variable [Inhabited α]

@[simp] theorem read_tabulate {n i : Nat} (f : Nat → α) (h : i < n) :
    read (tabulate n f) i = f i := by
  have hi : i < (List.range n).length := by simpa using h
  simp [read, tabulate, List.getElem?_eq_getElem hi]

@[simp] theorem vector_tabulate (n : Nat) (f : Nat → α) (i : Fin n) :
    vector n (tabulate n f) i = f i.val := read_tabulate f i.isLt

@[simp] theorem vector_replicate (n : Nat) (a : α) (i : Fin n) :
    vector n (List.replicate n a) i = a := by
  simp [vector, read]

@[simp] theorem vector_replace {n : Nat} {xs : List α} (h : xs.length = n)
    (f : Nat → α) (i : Fin n) : vector n (replace xs f) i = f i.val := by
  simp [replace, h]

/-- Setting one coordinate changes precisely that coordinate of the vector. -/
@[simp] theorem vector_set {n : Nat} {xs : List α} (h : xs.length = n)
    (i j : Fin n) (a : α) :
    vector n (xs.set i.val a) j = if j = i then a else vector n xs j := by
  by_cases he : j = i
  · subst j
    have hi : i.val < xs.length := h.symm ▸ i.isLt
    simp [vector, read, List.getElem?_set_self hi]
  · have hv : i.val ≠ j.val := fun eq => he (Fin.ext eq.symm)
    simp [vector, read, he, List.getElem?_set_ne hv]

/-- An exactly sized list represents its canonical coordinate function. -/
theorem view {n : Nat} {xs : List α} (h : xs.length = n) :
    CellView Fin.val Eq xs (vector n xs) := by
  constructor
  intro i
  have hi : i.val < xs.length := h.symm ▸ i.isLt
  exact ⟨xs[i.val], List.getElem?_eq_getElem hi, by simp [vector, read, hi]⟩

/-- An equality view already determines the canonical coordinate function. -/
theorem vector_eq {n : Nat} {xs : List α} {model : Fin n → α}
    (h : CellView Fin.val Eq xs model) : vector n xs = model :=
  h.snapshot default

/-- Equality of all finite coordinates and the prescribed lengths implies
list equality. -/
theorem ext {n : Nat} {xs ys : List α} (hx : xs.length = n) (hy : ys.length = n)
    (h : vector n xs = vector n ys) : xs = ys :=
  CellView.fin_ext (view hx) (h ▸ view hy) hx hy

end Engine.Coordinates
