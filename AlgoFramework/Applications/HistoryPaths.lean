import Applications.DirectedPaths
import Engine.Query
import Engine.Storage

namespace HistoryPaths
open Engine DirectedPaths

variable {n : Nat}

def visits (a b : Fin n) (xs : List (Fin n × Nat)) : Prop :=
  (∃ e ∈ xs, e.1 = a) ∧ (∃ e ∈ xs, e.1 = b)

def constraint (a b : Fin n) : Constraint (Fin n × Nat) (Bool × Bool) (visits a b) :=
  ((Constraint.any (fun e : Fin n × Nat => decide (e.1 = a))).both
    (Constraint.any (fun e : Fin n × Nat => decide (e.1 = b)))).congr (by
      intro xs
      simp [visits])

def shortest (g : Graph n) (source a b : Fin n) :=
  ((routing g source).query id (constraint a b) (Dictionary.indexed) (.heap _)).get

theorem correct (g : Graph n) (source a b : Fin n) :
    Optimum ((routing g source).Matching (visits a b)) (· ≤ ·) (shortest g source a b) :=
  (realizes g source).query (constraint a b) _ _

def heapBound (g : Graph n) (source a b : Fin n) :=
  (realizes g source).queryHeap (constraint a b) (Dictionary.indexed)

theorem agreement (g : Graph n) (source a b : Fin n) :
    shortest g source a b =
      ((routing g source).query id (constraint a b) Dictionary.functional (.list _)).get :=
  Optimum.unique (correct g source a b) ((realizes g source).query (constraint a b) _ _)
    (fun _ _ x y => Nat.le_antisymm x y)

def exampleGraph : Graph 3 := fun v =>
  if v = 0 then [(1, 1), (2, 1)] else if v = 1 then [(0, 1)] else []

#guard shortest exampleGraph 0 1 2 2 == some 3
#guard dijkstra exampleGraph 0 2 == some 1

end HistoryPaths
