import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction

/-! An append-only row table denotes persistent mathematical values.
Rows are interpreted in allocation order; address zero denotes a
distinguished null value. -/
namespace Engine

structure Arena (Row A : Type) where
  null : A
  decode : (Nat → A) → Row → A

namespace Arena

variable {Row A : Type} (a : Arena Row A)

/-- Address zero and missing addresses return the null value. -/
def lookup (vs : List A) : Nat → A
  | 0 => a.null
  | i + 1 => (vs[i]?).getD a.null

/-- Interpret every row using the already interpreted values. -/
def values (rows : List Row) : List A :=
  rows.foldl (fun vs row => vs ++ [a.decode (a.lookup vs) row]) []

def read (rows : List Row) (i : Nat) : A :=
  a.lookup (a.values rows) i

/-- A reference names an allocated value or the distinguished null. -/
def Refers (rows : List Row) (i : Nat) (v : A) : Prop :=
  i ≤ rows.length ∧ a.read rows i = v

@[simp] theorem values_nil : a.values [] = [] := rfl

@[simp] theorem values_snoc (rows : List Row) (row : Row) :
    a.values (rows ++ [row]) = a.values rows ++ [a.decode (a.read rows) row] := by
  simp [values, List.foldl_append]
  rfl

@[simp] theorem length_values (rows : List Row) : (a.values rows).length = rows.length := by
  induction rows using List.reverseRecOn <;> simp [*]

@[simp] theorem read_null (rows : List Row) : a.read rows 0 = a.null := rfl

theorem null_ref (rows : List Row) : a.Refers rows 0 a.null :=
  ⟨Nat.zero_le _, rfl⟩

/-- An appended row receives the next positive address. Its meaning
is fixed by the previous contents of the arena. -/
theorem read_allocated (rows : List Row) (row : Row) :
    a.read (rows ++ [row]) (rows.length + 1) = a.decode (a.read rows) row := by
  unfold read
  rw [values_snoc]
  change ((a.values rows ++ [a.decode (a.read rows) row])[rows.length]?).getD a.null = _
  rw [List.getElem?_append_right (by simp), length_values, Nat.sub_self]
  rfl

theorem append_ref (rows : List Row) (row : Row) :
    a.Refers (rows ++ [row]) (rows.length + 1) (a.decode (a.read rows) row) :=
  ⟨by simp, a.read_allocated rows row⟩

/-- Previously allocated references have the same value after a new
row is appended. -/
theorem read_snoc (rows : List Row) (row : Row) {i : Nat} (hi : i ≤ rows.length) :
    a.read (rows ++ [row]) i = a.read rows i := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold read
    rw [values_snoc]
    change ((a.values rows ++ [a.decode (a.read rows) row])[i]?).getD a.null =
      ((a.values rows)[i]?).getD a.null
    rw [List.getElem?_append_left (by rw [length_values]; omega)]

/-- Arbitrarily many subsequent allocations preserve every old reference. -/
theorem read_append (rows rest : List Row) {i : Nat} (hi : i ≤ rows.length) :
    a.read (rows ++ rest) i = a.read rows i := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton rest row ih =>
    rw [← List.append_assoc, a.read_snoc _ _ (by simp; omega), ih]

namespace Refers

variable {a} {rows : List Row} {i : Nat} {v w : A}

theorem extend (h : a.Refers rows i v) (rest : List Row) :
    a.Refers (rows ++ rest) i v :=
  ⟨by simpa only [List.length_append] using Nat.le_trans h.1 (Nat.le_add_right _ _),
    (a.read_append rows rest h.1).trans h.2⟩

theorem snoc (h : a.Refers rows i v) (row : Row) : a.Refers (rows ++ [row]) i v :=
  h.extend [row]

theorem unique (h : a.Refers rows i v) (g : a.Refers rows i w) : v = w :=
  h.2.symm.trans g.2

end Refers

/-- The interpretation of a row at index i uses only the prefix
before that row, whose allocated addresses are at most i. -/
theorem read_succ {rows : List Row} {i : Nat} {row : Row} (hr : rows[i]? = some row) :
    a.read rows (i + 1) = a.decode (a.read (rows.take i)) row := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have he := (List.getElem?_eq_some_iff.mp hr).2
  have hd := List.drop_eq_getElem_cons (l := rows) (i := i) hi
  rw [he] at hd
  have hs : rows = (rows.take i ++ [row]) ++ rows.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i rows, hd]
    simp [List.append_assoc]
  have hl : (rows.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  conv => lhs; rw [hs]
  rw [a.read_append _ _ (by simp [hl])]
  have eq := a.read_allocated (rows.take i) row
  rw [hl] at eq
  exact eq

/-- The meaning of a row depends only on addresses through k. This
permits a row to use values obtained through its earlier references. -/
def Depends (row : Row) (k : Nat) : Prop :=
  ∀ f g, (∀ i ≤ k, f i = g i) → a.decode f row = a.decode g row

namespace Depends
variable {a} {row : Row} {k l : Nat}

theorem weaken (h : a.Depends row k) (hle : k ≤ l) : a.Depends row l :=
  fun f g eq => h f g (fun i hi => eq i (Nat.le_trans hi hle))

end Depends

/-- Each appended row depends only on addresses already allocated. -/
inductive WellFormed : List Row → Prop
  | nil : WellFormed []
  | snoc {rows : List Row} {row : Row} :
      WellFormed rows → a.Depends row rows.length → WellFormed (rows ++ [row])

namespace WellFormed
variable {a} {rows : List Row} {i : Nat} {row : Row}

/-- Every stored row's dependency bound is its own zero-based index. -/
theorem dependsAt (h : a.WellFormed rows) (hr : rows[i]? = some row) : a.Depends row i := by
  induction h with
  | nil => simp at hr
  | @snoc rows next _ hd ih =>
    by_cases hi : i < rows.length
    · rw [List.getElem?_append_left hi] at hr
      exact ih hr
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at hr
      have hj := (List.getElem?_eq_some_iff.mp hr).1
      simp only [List.length_singleton] at hj
      have he : i = rows.length := by omega
      subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hr
      subst row
      exact hd

/-- A well-formed row may be decoded against the current arena, even
after later allocations. Its dependencies have kept their values. -/
theorem read (h : a.WellFormed rows) (hr : rows[i]? = some row) :
    a.read rows (i + 1) = a.decode (a.read rows) row := by
  rw [a.read_succ hr]
  apply h.dependsAt hr
  intro j hj
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have hj' : j ≤ (rows.take i).length := by rw [List.length_take_of_le (Nat.le_of_lt hi)]; exact hj
  have he := a.read_append (rows.take i) (rows.drop i) hj'
  rw [List.take_append_drop] at he
  exact he.symm

end WellFormed
end Arena
end Engine
