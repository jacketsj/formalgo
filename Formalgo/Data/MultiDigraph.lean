import Mathlib.Data.Set.Basic

/-!
# Directed multigraphs
Directed multigraphs with vertex sets, edge sets, and `(tail, head)` endpoints.
-/

namespace Formalgo

/-- A directed multigraph with vertices in `α` and edges in `β`. -/
structure MultiDigraph (α β : Type*) where
  /-- The vertex set. -/
  vertexSet : Set α
  /-- The edge set. -/
  edgeSet : Set β
  /-- The `(tail, head)` endpoints of each edge. -/
  endpoints : edgeSet → α × α
  /-- Every edge's endpoints lie in the vertex set. -/
  endpoints_mem : ∀ e, (endpoints e).1 ∈ vertexSet ∧ (endpoints e).2 ∈ vertexSet

namespace MultiDigraph

/-- The empty directed multigraph. -/
instance {α β : Type*} : EmptyCollection (MultiDigraph α β) :=
  ⟨⟨∅, ∅, fun e => e.2.elim, fun e => e.2.elim⟩⟩

instance {α β : Type*} : Inhabited (MultiDigraph α β) := ⟨∅⟩

end MultiDigraph

end Formalgo
