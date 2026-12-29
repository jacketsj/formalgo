import Engine.Numbering
import Engine.FiniteCoordinates

/-! Finite functions can be represented by lists in numbering order. -/

namespace Engine.Numbering

open scoped BigOperators

variable {ι κ α : Type} [Numbering ι] [Numbering κ]

/-- Materialize a finite function in the order specified by its numbering. -/
def table (f : ι → α) : List α :=
  Coordinates.materialize (fun i : Fin (count ι) => f (element i))

/-- Interpret a list as a finite function, using the default value for missing entries. -/
def fromTable (ι : Type) {α : Type} [Numbering ι] [Inhabited α]
    (xs : List α) (i : ι) : α :=
  Coordinates.read xs (index i)

@[simp] theorem length_table (f : ι → α) : (table f).length = count ι :=
  Coordinates.length_materialize _

@[simp] theorem read_table [Inhabited α] (f : ι → α) (i : ι) :
    Coordinates.read (table f) (index i) = f i := by
  change Coordinates.vector (count ι) (table f) ⟨index i, index_lt i⟩ = f i
  rw [table, Coordinates.vector_materialize, element_index]

@[simp] theorem fromTable_table [Inhabited α] (f : ι → α) :
    fromTable ι (table f) = f := by
  funext i
  exact read_table f i

private theorem index_injective : Function.Injective (index (ι := ι)) := by
  intro i j h
  exact equiv.symm.injective (Fin.ext h)

/-- Pointwise replacement updates exactly the entry at the corresponding list position. -/
@[simp] theorem table_update [DecidableEq ι] (f : ι → α) (i : ι) (a : α) :
    table (Function.update f i a) = (table f).set (index i) a := by
  letI : Inhabited α := ⟨a⟩
  let k : Fin (count ι) := ⟨index i, index_lt i⟩
  have h : (fun j : Fin (count ι) => Function.update f i a (element j)) =
      Function.update (fun j : Fin (count ι) => f (element j)) k a := by
    funext j
    have he : element j = i ↔ j = k := by
      rw [← element_index i]
      exact equiv.apply_eq_iff_eq
    simp only [Function.update_apply, he]
  unfold table
  rw [h, Coordinates.materialize_update]

@[simp] theorem table_fin {n : Nat} (f : Fin n → α) : table f = List.ofFn f := rfl

/-- The left summand occupies the first contiguous block. -/
@[simp] theorem table_sum (f : ι ⊕ κ → α) :
    table f = table (fun i => f (.inl i)) ++ table (fun j => f (.inr j)) := by
  unfold table Coordinates.materialize
  change List.ofFn (fun i : Fin (count ι + count κ) => f (element i)) = _
  rw [List.ofFn_add]
  change (List.ofFn fun i => f (element (Fin.castAdd (count κ) i))) ++
      (List.ofFn fun j => f (element (Fin.natAdd (count ι) j))) = _
  simp only [element_inl, element_inr]

/-- A product table consists of consecutive rows, one for each first component. -/
@[simp] theorem table_prod (f : ι × κ → α) :
    table f = (table (fun i => table (fun j => f (i, j)))).flatten := by
  unfold table Coordinates.materialize
  change List.ofFn (fun i : Fin (count ι * count κ) => f (element i)) = _
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply index_injective
  simp

@[simp] theorem table_bool (f : Bool → α) : table f = [f false, f true] := by
  unfold table Coordinates.materialize
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- The sum of the materialized list is the sum of the original finite function. -/
@[simp] theorem table_sum_values [Fintype ι] [AddCommMonoid α] (f : ι → α) :
    (table f).sum = ∑ i, f i := by
  rw [table, Coordinates.materialize, List.sum_ofFn]
  exact (Numbering.sum f).symm

end Engine.Numbering
