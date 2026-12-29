import Bench.Breadth
import Bench.Paths
import Bench.Depth

/-! A common small workload for the mathematical and lowered clients. -/
namespace References

def g : DijkstraTrial.Graph 4 := fun u v =>
  match u.val, v.val with
  | 0, 1 => some 7
  | 0, 2 => some 0
  | 2, 1 => some 1
  | 2, 2 => some 0
  | _, _ => none

def encode (x : Option ℕ) := x.elim 0 Nat.succ

def distances := (List.finRange 4).map fun v => encode ((Paths.run g 0).result v)
def hops := (List.finRange 4).map fun v =>
  encode ((BFSTrial.bfs (fun u v => (g u v).isSome) 0 4).result.2[v.val])

def triangle (i : Fin 4) : List (Fin 4) :=
  match i.val with
  | 0 => [1,2]
  | 1 => [0,2]
  | 2 => [0,1]
  | _ => []

def parents := (List.finRange 4).map fun v =>
  let s := (CursorDFS.run triangle 0).result.dfs
  if v ∈ s.unseen then 0 else ((s.path v)[1]?.getD v).val + 1

#guard distances == [1,2,1,0]
#guard hops == [1,2,2,0]
#guard parents == [1,1,2,0]
end References
