import Engine.Additive

open Engine

namespace SparseColumns

/-- Entries store the nonzero coefficients. A row may occur several times. -/
structure Column (K A : Type) [Zero A] where
  entries : List (K × A)
  nonzero : ∀ p ∈ entries, p.2 ≠ 0
  variableValue : A

variable {I K A : Type} [DecidableEq K] [CommRing A]

def coefficient (entries : List (K × A)) (row : K) : A :=
  ((entries.filter fun p => decide (p.1 = row)).map Prod.snd).sum

def columnValue (column : Column K A) (row : K) : A :=
  coefficient column.entries row * column.variableValue

def aggregate : Aggregate (Column K A) K A :=
  Aggregate.transform Column.entries (fun col => AddMonoidHom.mulRight col.variableValue)

variable [DecidableEq I] [Fintype I]

abbrev Edit (I K A : Type) [Zero A] := Aggregate.Edit I (Column K A)

def columnsAfter (edits : List (Edit I K A)) : I → Option (Column K A) :=
  edits.foldl Aggregate.revise (fun _ => none)

def matrixVectorProduct (columns : I → Option (Column K A)) (row : K) : A :=
  ∑ id, (columns id).elim 0 (fun col => columnValue col row)

def buildWith (D : Dictionary.Implementation I (Option (Column K A)))
    (C : Dictionary.Implementation K A) (edits : List (Edit I K A)) :
    aggregate.Index D C (columnsAfter edits) :=
  (aggregate.empty D C).batch edits

theorem row_correct (D : Dictionary.Implementation I (Option (Column K A)))
    (C : Dictionary.Implementation K A) (edits : List (Edit I K A)) (row : K) :
    (buildWith D C edits).get row = matrixVectorProduct (columnsAfter edits) row :=
  (buildWith D C edits).get_eq row

def storedLength (col : Option (Column K A)) : Nat :=
  col.elim 0 (fun c => c.entries.length)

theorem changes_length (col : Option (Column K A)) :
    (aggregate.changes col).length = storedLength col := by
  cases col <;> simp [Aggregate.changes, aggregate, storedLength]

/-- Each increment is one cache lookup and update. An edit also performs
one record lookup and update. -/
theorem exact_write_cost {D : Dictionary.Implementation I (Option (Column K A))}
    {C : Dictionary.Implementation K A} {columns : I → Option (Column K A)}
    (index : aggregate.Index D C columns) (edit : Edit I K A) :
    (index.write edit).increments = index.increments +
      (storedLength (columns edit.1) + storedLength edit.2) := by
  rw [index.increments_write, changes_length, changes_length]

theorem dictionaries_agree
    (D D' : Dictionary.Implementation I (Option (Column K A)))
    (C C' : Dictionary.Implementation K A) (edits : List (Edit I K A)) :
    (buildWith D C edits).get = (buildWith D' C' edits).get :=
  (buildWith D C edits).agree (buildWith D' C' edits)

private def firstColumn : Column Nat Int where
  entries := [(0, 3), (0, -1), (1, -2)]
  nonzero := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  variableValue := 4

private def secondColumn : Column Nat Int where
  entries := [(0, -5)]
  nonzero := by
    intro p hp
    simp at hp
    subst p
    decide
  variableValue := 2

/-- Values at rows 0 and 1 before and after deleting column 0. -/
def exampleResults : (Int × Int) × (Int × Int) :=
  let before := buildWith Dictionary.indexed Dictionary.indexed
    ([(0, some firstColumn), (1, some secondColumn)] : List (Edit (Fin 2) Nat Int))
  let after := before.write (0, none)
  ((before.get 0, before.get 1), (after.get 0, after.get 1))

#guard exampleResults == ((-2, -8), (-10, 0))

end SparseColumns
