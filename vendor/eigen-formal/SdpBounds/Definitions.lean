import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Definitions used by the theorem statements

This file defines vertex distributions, graph minors, and orientable graph
genus. Reweighted eigenvalues are defined from `I - P` in
`SdpBounds.Transition`.

A rotation system records a cyclic order of the oriented edges leaving each
vertex.  It is the standard combinatorial encoding of an orientable cellular
embedding: replace every vertex by an oriented disc, attach an untwisted band
for every edge in the recorded cyclic order, and cap every resulting boundary
cycle by a disc.  Thus the cycles obtained by reversing a dart and moving
backward around its new vertex are precisely the faces.  Euler's formula then
reads

`vertices - edges + faces = 2 * components - 2 * genus`.

Isolated vertices have no darts, so each is counted separately as a spherical
component with one face.
-/

namespace SdpBounds

variable {V : Type} [Fintype V]

/-- A strictly positive probability distribution on a finite type. -/
structure PositiveProbability (V : Type) [Fintype V] where
  weight : V → ℝ
  positive : ∀ v, 0 < weight v
  sum_weight : ∑ v, weight v = 1

instance : CoeFun (PositiveProbability V) (fun _ => V → ℝ) :=
  ⟨PositiveProbability.weight⟩

/-- The largest vertex weight in a positive probability distribution. -/
noncomputable def PositiveProbability.maxWeight [Nonempty V]
    (π : PositiveProbability V) : ℝ :=
  sSup (Set.range π)

/-- `H` is a minor of `G` when the vertices of `H` can be represented by
pairwise disjoint connected branch sets in `G`, with adjacent branch sets
joined by an edge of `G`. -/
def IsGraphMinor {W : Type} [Fintype W] (H : SimpleGraph W)
    (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (Pairwise fun x y => Disjoint (branch x) (branch y)) ∧
    (∀ x, (G.induce (branch x)).Connected) ∧
    ∀ ⦃x y⦄, H.Adj x y →
      ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v

/-- A graph is `K_h`-minor-free when the complete graph on `h` vertices is
not one of its minors. -/
def IsKhMinorFree (G : SimpleGraph V) (h : ℕ) : Prop :=
  ¬IsGraphMinor (SimpleGraph.completeGraph (Fin h)) G

/-- A cyclic order of the oriented edges leaving every vertex of `G`.

`rotation` stays at the initial vertex of a dart, and `one_vertex_cycle` says
that all darts with the same initial vertex lie in one cycle of that
permutation. -/
structure RotationSystem (G : SimpleGraph V) where
  rotation : Equiv.Perm G.Dart
  stays_at_vertex : ∀ d, (rotation d).fst = d.fst
  one_vertex_cycle : ∀ d e, d.fst = e.fst → rotation.SameCycle d e

/-- Reversing the direction of an oriented edge is a permutation. -/
def reverseDart (G : SimpleGraph V) : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_involutive
  right_inv := SimpleGraph.Dart.symm_involutive

/-- One step along a face boundary: reverse the current dart, then take the
previous dart in the cyclic order at the vertex just reached. -/
def RotationSystem.nextAroundFace {G : SimpleGraph V} (R : RotationSystem G) :
    Equiv.Perm G.Dart :=
  (reverseDart G).trans R.rotation.symm

/-- A face boundary is one cycle of `nextAroundFace`. -/
abbrev RotationSystem.Face {G : SimpleGraph V} (R : RotationSystem G) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.nextAroundFace)

/-- The number of discs obtained by capping face-boundary cycles.  An isolated
vertex contributes one additional disc because it has no dart cycle. -/
noncomputable def RotationSystem.numberOfFaces {G : SimpleGraph V}
    (R : RotationSystem G) : ℕ :=
  Nat.card R.Face + Nat.card {v : V // G.IsIsolated v}

/-- The graph has orientable genus at most `g`: some cyclic ordering of its
edge ends produces, by the disc-and-band construction above, a capped
orientable surface of genus `h ≤ g`.  The displayed equality is exactly
Euler's formula for that surface, component by component. -/
def OrientableGenusAtMost (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ R : RotationSystem G, ∃ h ≤ g,
    (Fintype.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces =
      2 * Nat.card G.ConnectedComponent - 2 * h

end SdpBounds
