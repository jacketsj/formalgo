import Engine.MethodGather

/-!
# Arrays for rows of variable length

Freeze a collection of rows once. Further reads and length queries
go through the two array indices. The logical list view is used only
in correctness statements.
-/

namespace Engine.IndexRows

variable {n : Nat} {α : Type}

abbrev Table (α : Type) (n : Nat) := Vector (Array α) n

def pack (r : Fin n → List α) : Table α n :=
  Vector.ofFn fun i => (r i).toArray

def length (a : Table α n) (i : Fin n) := a[i.val].size

def get (a : Table α n) (i : Fin n) (j : Fin (length a i)) : α :=
  a[i.val][j.val]'j.isLt

def getD (a : Table α n) (i : Fin n) (j : Nat) (d : α) : α :=
  (a[i.val][j]?).getD d

def view (a : Table α n) (i : Fin n) := a[i.val].toList

-- Sketch: Reading a newly packed row recovers its contents.
theorem view_pack (r : Fin n → List α) : view (pack r) = r := by
  funext i
  simp [view, pack]

-- Sketch: The stored length agrees with the list length.
theorem length_view (a : Table α n) (i : Fin n) : (view a i).length = length a i := by
  simp [view, length]

-- Sketch: Optional reads agree at valid and missing indices.
theorem getD_view (a : Table α n) (i : Fin n) (j : Nat) (d : α) :
    (view a i).getD j d = getD a i j d := by
  simp [view, getD, List.getD_eq_getElem?_getD]

end Engine.IndexRows
