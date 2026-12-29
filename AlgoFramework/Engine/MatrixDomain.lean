import Engine.FamilyDomain
import Engine.IndexChoice

/-! A dense row-major list represents a finite matrix. -/

namespace Engine.Rectangle

variable {α : Type*} [Inhabited α] {m n : Nat}

/-- Materialize the entries in row-major order. -/
def materialize (f : Fin m → Fin n → α) : List α :=
  tabulate m n fun i j => if hi : i < m then
    if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else default
  else default

@[simp] theorem length_materialize (f : Fin m → Fin n → α) :
    (materialize f).length = m * n := length_tabulate _ _ _

@[simp] theorem read_materialize (f : Fin m → Fin n → α) (i : Fin m) (j : Fin n) :
    read n (materialize f) i.val j.val = f i j := by
  simp [materialize, i.isLt, j.isLt]

@[simp] theorem matrix_materialize (f : Fin m → Fin n → α) :
    matrix m n (materialize f) = f := by
  funext i j
  exact read_materialize f i j

/-- Two equally sized rectangular tables agree if all their coordinates agree. -/
theorem matrix_ext {xs ys : List α} (hx : xs.length = m * n) (hy : ys.length = m * n)
    (h : matrix m n xs = matrix m n ys) : xs = ys := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < m * n
  · have hn : 0 < n := by
      by_contra hz
      have : n = 0 := by omega
      simp [this] at hk
    have hi : k / n < m := (Nat.div_lt_iff_lt_mul hn).2 hk
    have hj : k % n < n := Nat.mod_lt _ hn
    have he : k / n * n + k % n = k := by
      simpa [Nat.mul_comm] using Nat.div_add_mod k n
    have eq := congrFun (congrFun h ⟨k / n, hi⟩) ⟨k % n, hj⟩
    change (xs[k / n * n + k % n]?).getD default =
      (ys[k / n * n + k % n]?).getD default at eq
    rw [he, List.getElem?_eq_getElem (by rwa [hx]), List.getElem?_eq_getElem (by rwa [hy])] at eq
    simpa only [List.getElem?_eq_getElem (by rwa [hx]), List.getElem?_eq_getElem (by rwa [hy]),
      Option.getD_some, Option.some.injEq] using eq
  · rw [List.getElem?_eq_none (by rw [hx]; omega),
      List.getElem?_eq_none (by rw [hy]; omega)]

/-- A natural-index tabulation materializes an agreeing finite matrix. -/
theorem materialize_eq {f : Fin m → Fin n → α} {g : Nat → Nat → α}
    (h : ∀ i j, f i j = g i.val j.val) : materialize f = tabulate m n g := by
  apply matrix_ext (length_materialize f) (length_tabulate _ _ _)
  funext i j
  rw [matrix_materialize, matrix_tabulate, h]

/-- Re-materializing a list's matrix view recovers the exact list. -/
theorem materialize_matrix {xs : List α} (h : xs.length = m * n) :
    materialize (matrix m n xs) = xs :=
  matrix_ext (length_materialize _) h (matrix_materialize _)

end Engine.Rectangle

namespace Engine.Domain

/-- Encode a finite rectangular matrix into a row-major list. -/
def grid (m n : Nat) (α : Type) [Inhabited α] : Domain (Fin m → Fin n → α) (List α) where
  encode := Rectangle.materialize
  decode := Rectangle.matrix m n
  left := Rectangle.matrix_materialize

@[simp] theorem encode_grid {m n : Nat} {α : Type} [Inhabited α] (f : Fin m → Fin n → α) :
    (grid m n α).encode f = Rectangle.materialize f := rfl

@[simp] theorem decode_grid (m n : Nat) {α : Type} [Inhabited α] (xs : List α) :
    (grid m n α).decode xs = Rectangle.matrix m n xs := rfl

/-- A valid rectangular representation has exactly the prescribed number of entries. -/
@[simp] theorem valid_grid (m n : Nat) {α : Type} [Inhabited α] (xs : List α) :
    (grid m n α).valid xs ↔ xs.length = m * n := by
  change Rectangle.materialize (Rectangle.matrix m n xs) = xs ↔ xs.length = m * n
  constructor
  · intro h
    rw [← h, Rectangle.length_materialize]
  · exact Rectangle.materialize_matrix

variable {A X Y : Type} [Inhabited X] [Inhabited Y]

/-- A two-field code can be lifted through both finite axes before
either projection is materialized. -/
def gridPair (m n : Nat) (d : Domain A (X × Y)) :
    Domain (Fin m → Fin n → A) (List X × List Y) :=
  let rows := pointwise (Fin m) ((pointwise (Fin n) d).comp (split (Fin n) X Y))
  (rows.comp (split (Fin m) (Fin n → X) (Fin n → Y))).comp
    ((grid m n X).prod (grid m n Y))

@[simp] theorem encode_gridPair {m n : Nat} (d : Domain A (X × Y)) (f : Fin m → Fin n → A) :
    (gridPair m n d).encode f =
      (Rectangle.materialize (fun i j => (d.encode (f i j)).1),
       Rectangle.materialize (fun i j => (d.encode (f i j)).2)) := rfl

@[simp] theorem valid_gridPair {m n : Nat} (d : Domain A (X × Y)) (out : List X × List Y) :
    (gridPair m n d).valid out ↔ out.1.length = m * n ∧ out.2.length = m * n ∧
      ∀ i : Fin m, ∀ j : Fin n,
        d.valid (Rectangle.matrix m n out.1 i j, Rectangle.matrix m n out.2 i j) := by
  simp [gridPair, and_assoc]

end Engine.Domain
