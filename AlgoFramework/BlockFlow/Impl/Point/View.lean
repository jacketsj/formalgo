import BlockFlow.Impl.Point.Prices

/-!
# Extensional interface of a price schedule

The consumers ask for a boundary or for one output row evaluated
at the new cut coefficients. Sharing is explicit in the indexed
view. The specification quantifies over arbitrary opaque scalars.
-/

namespace BlockFlow.Impl.Point

open Engine

variable {V : Type} {n m J L K : ℕ}

/-- The four lists used by the arithmetic part of a point update. -/
structure View (V : Type) (n m L : ℕ) where
  boundary : Fin L → List (Fin (m + m))
  balance : (Fin L → V) → Fin n → List V
  plus : (Fin L → V) → Fin m → List V
  minus : (Fin L → V) → Fin m → List V

/-- Materialize row terms by indexing into the cut coefficient vector. -/
def indexed (p : Plan n m L) : View V n m L where
  boundary := Buckets.row p.boundary
  balance q i := (Buckets.row p.balance i).map q
  plus q i := (Buckets.row p.plus i).map q
  minus q i := (Buckets.row p.minus i).map q

variable (x : IpmIn V n m J L K)

/-- Reference filter from the original update. -/
def select {N : ℕ} (l : List (Fin N × Fin L)) (q : Fin L → V) (i : Fin N) : List V :=
  l.filterMap fun p => if p.1 = i then some (q p.2) else none

/-- Dense reference used only in the refinement proof. -/
def dense : View V n m L where
  boundary := reference x
  balance := select (Buckets.entries (members x))
  plus := select (sideKeys x true)
  minus := select (sideKeys x false)

-- Sketch: Boundaries are sorted by construction. At the other three
-- fields, stable scatter commutes with evaluation at every coefficient vector.
theorem indexed_prepare : indexed (prepare x) = dense x := by
  simp only [indexed, prepare, dense, side_eq]
  congr 1
  · exact funext (row_events x)
  all_goals
    funext q i
    exact Buckets.row_build_map _ _ _

end BlockFlow.Impl.Point
