import Applications.PipelineSource
import Engine.Deploy

namespace Pipeline
open Engine

variable {K J : Type}

variable [Fintype K] [DecidableEq K] [Dictionary.Storage K]

def answer (s : System K) (limit : Nat) (members : J → List K) :
    Answer (Feasible s limit members) id :=
  (s.realizes.filter (constraint limit)).group members

def heapBound (s : System K) (limit : Nat) := (s.realizes.filter_spec (constraint limit)).2

private def exampleSystem : System (Fin 4) where
  starts := [(0, 0), (1, 2)]
  operations k :=
    if k = 0 then [⟨2, 1, 0, 3, false⟩]
    else if k = 1 then [⟨2, 0, 1, 0, false⟩]
    else if k = 2 then [⟨3, 0, 1, 1, true⟩]
    else []

#guard (answer exampleSystem 3 (fun (_ : Unit) => [3])).get () == some 4
#guard (answer exampleSystem 4 (fun (_ : Unit) => [3])).get () == some 2

end Pipeline
