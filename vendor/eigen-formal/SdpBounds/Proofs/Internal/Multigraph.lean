import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Finite loopless multigraph definition

The paper permits parallel edges and its SDP has one constraint for every
edge.  We therefore use a finite edge type with two endpoints.  Choosing which
endpoint is called `source` is only an orientation of the notation: every
definition below is symmetric in the two endpoints.

Mathlib's `Graph` supplies general incidence multigraphs, but the pinned
mathlib revision has no definition of orientable graph genus or of a rotation
system.  The finite presentation here keeps the statement independent of an
ambient vertex or edge type and makes `|V|` and `|E|` literal `Fintype` cards.
-/

namespace SdpBounds

/-- A finite undirected loopless multigraph. Parallel edges are allowed. -/
structure Multigraph where
  Vertex : Type
  Edge : Type
  vertexFintype : Fintype Vertex
  edgeFintype : Fintype Edge
  vertexDecidableEq : DecidableEq Vertex
  edgeDecidableEq : DecidableEq Edge
  source : Edge → Vertex
  target : Edge → Vertex
  loopless : ∀ e, source e ≠ target e

attribute [instance] Multigraph.vertexFintype Multigraph.edgeFintype
  Multigraph.vertexDecidableEq Multigraph.edgeDecidableEq

end SdpBounds

namespace SdpBounds.Multigraph

/-- The two ends, or darts, of every edge. -/
abbrev Dart (G : Multigraph) := G.Edge × Bool

instance (G : Multigraph) : Fintype G.Dart := inferInstance
instance (G : Multigraph) : DecidableEq G.Dart := inferInstance

/-- The vertex incident with a dart. -/
def dartVertex (G : Multigraph) : G.Dart → G.Vertex
  | (e, false) => G.source e
  | (e, true) => G.target e

/-- Reversal of a dart across its edge. -/
def reverseDart (G : Multigraph) : Equiv G.Dart G.Dart where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv d := by cases d with | mk e b => cases b <;> rfl
  right_inv d := by cases d with | mk e b => cases b <;> rfl

/-- Adjacency in the underlying undirected multigraph. -/
def Adjacent (G : Multigraph) (u v : G.Vertex) : Prop :=
  ∃ e, (G.source e = u ∧ G.target e = v) ∨
    (G.source e = v ∧ G.target e = u)

/-- Reachability in the underlying undirected multigraph. -/
def Reachable (G : Multigraph) (u v : G.Vertex) : Prop :=
  Relation.ReflTransGen G.Adjacent u v

/-- A vertex is isolated when no dart is incident with it. -/
def IsIsolated (G : Multigraph) (v : G.Vertex) : Prop :=
  ∀ d, G.dartVertex d ≠ v

/-- The number of isolated vertices. -/
noncomputable def isolatedCount (G : Multigraph) : ℕ :=
  @Fintype.card {v : G.Vertex // G.IsIsolated v} (Fintype.ofFinite _)

end SdpBounds.Multigraph
