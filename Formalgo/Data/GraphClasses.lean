import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Graph classes and vertex separators
Topological, minor-free, induced-minor-free, and geometric graph classes, and vertex separators.
-/

namespace Formalgo.GraphClasses

/-- Vertex boundary `∂S = {v ∉ S | ∃ u ∈ S, G.Adj u v}`. -/
def boundary {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}

/-- Size of the smaller of the two vertex boundaries `∂S` and `∂Sᶜ`; deleting that boundary
separates `S` from `Sᶜ` into parts of size at most `max |S| |Sᶜ|`. -/
noncomputable def sepSize {V : Type*} (G : SimpleGraph V) (S : Set V) : ℕ :=
  min (boundary G S).ncard (boundary G Sᶜ).ncard

/-- Cyclic order of darts around each vertex of `G`. -/
structure RotationSystem {V : Type*} (G : SimpleGraph V) where
  /-- Permutation sending each dart to the next dart in cyclic order around its source vertex. -/
  rotation : Equiv.Perm G.Dart
  /-- Each dart stays at the same source vertex under `rotation`. -/
  stays_at_vertex : ∀ d, (rotation d).fst = d.fst
  /-- All darts at the same vertex form a single cycle of `rotation`. -/
  one_vertex_cycle : ∀ d e, d.fst = e.fst → rotation.SameCycle d e

/-- One step along a face boundary of a rotation system. -/
def RotationSystem.nextAroundFace {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) : Equiv.Perm G.Dart :=
  (Function.Involutive.toPerm SimpleGraph.Dart.symm SimpleGraph.Dart.symm_involutive).trans
    R.rotation.symm

/-- Number of faces of a rotation system (face cycles plus one disc per isolated vertex). -/
noncomputable def RotationSystem.numberOfFaces {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid R.nextAroundFace)) +
    Nat.card {v : V // G.IsIsolated v}

/-- `G` embeds on an orientable surface of total genus at most `g`. -/
def OrientableGenusAtMost {V : Type*} [Finite V] (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ R : RotationSystem G, ∃ h ≤ g,
    (Nat.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces =
      2 * Nat.card G.ConnectedComponent - 2 * h

/-- `H` is a minor of `G` (disjoint connected branch sets with a cross-branch edge for each edge
of `H`). -/
def IsGraphMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (Pairwise fun x y => Disjoint (branch x) (branch y)) ∧
    (∀ x, (G.induce (branch x)).Connected) ∧
    ∀ ⦃x y⦄, H.Adj x y → ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v

/-- `G` has no `K_h` minor. -/
def CliqueMinorFree {V : Type*} (G : SimpleGraph V) (h : ℕ) : Prop :=
  ¬ IsGraphMinor (SimpleGraph.completeGraph (Fin h)) G

/-- `H` is an induced minor of `G` (disjoint connected branch sets whose cross-branch edges match
`H` exactly). -/
def IsInducedMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (Pairwise fun x y => Disjoint (branch x) (branch y)) ∧
    (∀ x, (G.induce (branch x)).Connected) ∧
    ∀ ⦃x y⦄, x ≠ y → (H.Adj x y ↔ ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v)

/-- `G` has no `H` induced minor. -/
def IsInducedMinorFree {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ¬ IsInducedMinor H G

/-- Intersection graph of connected vertex subsets (regions) in a host graph `H`. -/
def IsRegionIntersectionGraph {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ region : V → Set W,
    (∀ v, (H.induce (region v)).Connected) ∧
    ∀ u v, G.Adj u v ↔ u ≠ v ∧ (region u ∩ region v).Nonempty

/-- Exact intersection graph of closed Euclidean balls and spheres of positive radius in `ℝ^d`. -/
def IsMixedBallSphereGraph {V : Type*} (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (isBall : V → Bool) (c : V → EuclideanSpace ℝ (Fin d)) (r : V → ℝ),
    let region v := if isBall v then Metric.closedBall (c v) (r v) else Metric.sphere (c v) (r v)
    (∀ v, 0 < r v) ∧
    ∀ u v, G.Adj u v ↔ u ≠ v ∧ (region u ∩ region v).Nonempty

/-- Spanning subgraph of a `k`-nearest-neighbor graph on distinct points in `ℝ^d`. -/
def IsKNNSubgraph {V : Type*} (d k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (c : V → EuclideanSpace ℝ (Fin d)) (N : V → Set V),
    Function.Injective c ∧ (∀ u, (N u).Finite ∧ (N u).ncard ≤ k) ∧ (∀ u, u ∉ N u) ∧
    (∀ u v, G.Adj u v → v ∈ N u ∨ u ∈ N v) ∧
    ∀ u v w, v ∈ N u → w ∉ N u → w ≠ u → dist (c u) (c v) ≤ dist (c u) (c w)

/-- Spanning subgraph of a `p`-ply ball-intersection graph in `ℝ^d`: ply counts open balls
(`dist q (c v) < r v`) containing any point `q`, while edges join vertices whose closed balls
intersect (`dist (c u) (c v) ≤ r u + r v`). -/
def IsPlyBallSubgraph {V : Type*} (d p : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (c : V → EuclideanSpace ℝ (Fin d)) (r : V → ℝ),
    (∀ v, 0 < r v) ∧
    (∀ q : EuclideanSpace ℝ (Fin d),
      {v | dist q (c v) < r v}.Finite ∧ {v | dist q (c v) < r v}.ncard ≤ p) ∧
    ∀ u v, G.Adj u v → dist (c u) (c v) ≤ r u + r v

end Formalgo.GraphClasses
