import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic

/-!
# Directed multigraphs
Directed multigraphs with vertex sets, edge sets, and `(tail, head)` endpoints.
-/

namespace Formalgo

/-- A directed multigraph with vertices in `α` and edges in `β`. Carrying explicit `vertexSet` and
`edgeSet` ensures `MultiDigraph (Fin n) (Fin m)` is inhabited even when `n = 0 < m`, as required
by `Code`. -/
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

/-- All vertices in `α` and edges in `β` are present in `G`. -/
def IsFull {α β : Type*} (G : MultiDigraph α β) : Prop :=
  G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ

/-- The tail (source) vertex of edge `e`. -/
def tail {α β : Type*} (G : MultiDigraph α β) (e : G.edgeSet) : α :=
  (G.endpoints e).1

/-- The head (target) vertex of edge `e`. -/
def head {α β : Type*} (G : MultiDigraph α β) (e : G.edgeSet) : α :=
  (G.endpoints e).2

/-- Total weight of edges entering vertex `v`. -/
noncomputable def inflow {α β R : Type*} [Fintype β] [AddCommMonoid R]
    (G : MultiDigraph α β) (f : G.edgeSet → R) (v : α) : R :=
  open Classical in ∑ e : G.edgeSet, if G.head e = v then f e else 0

/-- Total weight of edges leaving vertex `v`. -/
noncomputable def outflow {α β R : Type*} [Fintype β] [AddCommMonoid R]
    (G : MultiDigraph α β) (f : G.edgeSet → R) (v : α) : R :=
  open Classical in ∑ e : G.edgeSet, if G.tail e = v then f e else 0

/-- Net inflow `inflow - outflow` at vertex `v`. -/
noncomputable def netIn {α β R : Type*} [Fintype β] [AddCommGroup R]
    (G : MultiDigraph α β) (f : G.edgeSet → R) (v : α) : R :=
  G.inflow f v - G.outflow f v

/-- Total capacity of edges leaving `S` and entering `Sᶜ`. -/
noncomputable def cutCapacity {α β R : Type*} [Fintype β] [AddCommMonoid R]
    (G : MultiDigraph α β) (cap : G.edgeSet → R) (S : Set α) : R :=
  open Classical in
  ∑ e : G.edgeSet, if G.tail e ∈ S ∧ G.head e ∉ S then cap e else 0

/-- Out-vertex boundary `∂⁺S = {v ∉ S | ∃ e = (u, v), u ∈ S}`. -/
def vertexBoundary {α β : Type*} (G : MultiDigraph α β) (S : Set α) : Set α :=
  {v | v ∉ S ∧ ∃ e : G.edgeSet, G.tail e ∈ S ∧ G.head e = v}

/-- Underlying undirected simple graph of `G` (forgetting directions, loops, and multiplicity). -/
def underlying {α β : Type*} (G : MultiDigraph α β) : SimpleGraph α :=
  SimpleGraph.fromRel fun u v => ∃ e : G.edgeSet, G.endpoints e = (u, v)

end MultiDigraph

end Formalgo
