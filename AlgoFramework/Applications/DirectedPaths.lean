import Applications.PathsSource
import Engine.Materialize

namespace DirectedPaths
open Engine

variable {n : Nat}

def dijkstra (g : Graph n) (source : Fin n) :=
  (routing g source).output id (Dictionary.treeMap compare) (.heap _)

theorem correct (g : Graph n) (source : Fin n) :
    Optimum (Walk g source) (· ≤ ·) (dijkstra g source) :=
  (realizes g source).correct _ _

def heapBound (g : Graph n) (source : Fin n) :=
  (realizes g source).heap (Dictionary.treeMap compare)

theorem agreement (g : Graph n) (source : Fin n) :
    dijkstra g source = (routing g source).output id Dictionary.functional (.list _) :=
  (realizes g source).agree _ _ (fun _ _ a b => Nat.le_antisymm a b) _ _

end DirectedPaths
