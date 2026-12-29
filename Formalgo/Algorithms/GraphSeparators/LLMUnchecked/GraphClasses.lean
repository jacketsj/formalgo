import Mathlib

set_option linter.all false

/-!
# Graph classes for balanced vertex separators

Self-contained definitions of the topological, minor/induced-minor, geometric intersection and
proximity, and metric decomposition graph classes covered by
`Formalgo.Algorithms.GraphSeparators.Statement`.
-/

namespace Formalgo.Algorithms.GraphSeparators.LLMUnchecked

/-! ## 1. Orientable genus and planarity -/

/-- A cyclic order of the oriented edges (darts) leaving every vertex of `G`. -/
structure RotationSystem {V : Type*} (G : SimpleGraph V) where
  rotation : Equiv.Perm G.Dart
  stays_at_vertex : ∀ d, (rotation d).fst = d.fst
  one_vertex_cycle : ∀ d e, d.fst = e.fst → rotation.SameCycle d e

/-- Reversing the direction of an oriented edge is a permutation. -/
def reverseDart {V : Type*} (G : SimpleGraph V) : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_involutive
  right_inv := SimpleGraph.Dart.symm_involutive

/-- One step along a face boundary of a rotation system. -/
def RotationSystem.nextAroundFace {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) : Equiv.Perm G.Dart :=
  (reverseDart G).trans R.rotation.symm

/-- A face boundary is one cycle of `nextAroundFace`. -/
abbrev RotationSystem.Face {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.nextAroundFace)

/-- Number of faces obtained by capping face-boundary cycles plus one disc per isolated vertex. -/
noncomputable def RotationSystem.numberOfFaces {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) : ℕ :=
  Nat.card R.Face + Nat.card {v : V // G.IsIsolated v}

/-- `G` has orientable genus at most `g` if it admits a rotation system whose capped
orientable surface has genus `h ≤ g` by Euler's formula. -/
def OrientableGenusAtMost {V : Type*} [Fintype V] (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ R : RotationSystem G, ∃ h ≤ g,
    (Fintype.card V : ℤ) - Nat.card G.edgeSet + R.numberOfFaces =
      2 * Nat.card G.ConnectedComponent - 2 * h

/-- A finite simple graph is planar iff it has orientable genus at most `0`. -/
def IsPlanar {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  OrientableGenusAtMost G 0

/-! ## 2. Minors, induced minors, and region-intersection graphs -/

/-- `H` is a minor of `G` via pairwise disjoint connected branch sets with adjacent branch sets
joined by an edge. -/
def IsGraphMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (Pairwise fun x y => Disjoint (branch x) (branch y)) ∧
    (∀ x, (G.induce (branch x)).Connected) ∧
    ∀ ⦃x y⦄, H.Adj x y → ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v

/-- `G` is `K_h`-minor-free when `K_h` is not a minor of `G`. -/
def IsKhMinorFree {V : Type*} (G : SimpleGraph V) (h : ℕ) : Prop :=
  ¬ IsGraphMinor (SimpleGraph.completeGraph (Fin h)) G

/-- `H` is an induced minor of `Γ` via nonempty pairwise disjoint connected branch sets whose
exact inter-branch adjacencies match `H.Adj`. -/
def IsInducedMinorOf {k n : ℕ} (H : SimpleGraph (Fin k)) (Γ : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin k → Finset (Fin n),
    (∀ x, (B x).Nonempty) ∧
    (∀ x y, x ≠ y → Disjoint (B x) (B y)) ∧
    (∀ x, (Γ.induce {v : Fin n | v ∈ B x}).Connected) ∧
    (∀ x y, x ≠ y → (H.Adj x y ↔ ∃ u ∈ B x, ∃ v ∈ B y, Γ.Adj u v))

/-- `Γ` is `H`-induced-minor-free when `H` is not an induced minor of `Γ`. -/
def IsInducedMinorFree {k n : ℕ} (H : SimpleGraph (Fin k)) (Γ : SimpleGraph (Fin n)) : Prop :=
  ¬ IsInducedMinorOf H Γ

/-- `Γ` is a region-intersection graph over `H_host` if vertices correspond to nonempty connected
regions in `H_host` and distinct vertices are adjacent iff their regions intersect. -/
def IsRegionIntersectionGraph {n N : ℕ} (H_host : SimpleGraph (Fin N))
    (Γ : SimpleGraph (Fin n)) : Prop :=
  ∃ R : Fin n → Finset (Fin N),
    (∀ v : Fin n, (R v).Nonempty) ∧
    (∀ v : Fin n, (H_host.induce (R v : Set (Fin N))).Connected) ∧
    (∀ u v : Fin n, Γ.Adj u v ↔ u ≠ v ∧ (R u ∩ R v).Nonempty)

/-! ## 3. Geometric intersection and proximity graphs in `ℝ^d` -/

/-- A closed Euclidean ball (`isBall = true`) or Euclidean sphere (`isBall = false`) in `ℝ^d`. -/
def mixedObj {d : ℕ} (isBall : Bool) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  if isBall then Metric.closedBall c r else Metric.sphere c r

/-- Mixed ball–sphere intersection graph in `ℝ^d` (`1 ≤ d`), subsuming ball graphs
(`isBall = fun _ => true`) and hollow-sphere graphs (`isBall = fun _ => false`). -/
def IsMixedBallSphereGraph {n : ℕ} (d : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧
  ∃ (isBall : Fin n → Bool) (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
    (∀ v, 0 < r v) ∧
    (∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)

/-- A subgraph of a `k`-nearest-neighbor (`k`-NN) graph in `ℝ^d` (`1 ≤ d`, `1 ≤ k`; each vertex
has at most `k` nearest neighbors in `N u`). -/
def IsKNNGraph {n : ℕ} (d k : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧ 1 ≤ k ∧
  ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (N : Fin n → Finset (Fin n)),
    Function.Injective c ∧
    (∀ u, (N u).card ≤ k) ∧
    (∀ u, u ∉ N u) ∧
    (∀ u v, Γ.Adj u v → v ∈ N u ∨ u ∈ N v) ∧
    (∀ u v w, v ∈ N u → w ∉ N u → w ≠ u → dist (c u) (c v) ≤ dist (c u) (c w))

/-- A subgraph of a `p`-ply ball-intersection graph in `ℝ^d` (`1 ≤ d`, `1 ≤ p`; `p = 1`
corresponds to kissing sphere graphs). -/
def IsPlyBallGraph {n : ℕ} (d p : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧ 1 ≤ p ∧
  ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
    (∀ v, 0 < r v) ∧
    (∀ q : EuclideanSpace ℝ (Fin d),
      (Finset.univ.filter fun v => dist q (c v) < r v).card ≤ p) ∧
    (∀ u v, Γ.Adj u v → dist (c u) (c v) ≤ r u + r v)

/-! ## 4. Vertex-weighted shortest-path metrics and decompositions -/

/-- Vertex-weighted length of a walk summing `(ℓ(a) + ℓ(b)) / 2` along every edge. -/
noncomputable def vertexPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)} (ℓ : Fin n → ℝ) :
    ∀ {u v : Fin n}, Γ.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) _ p => (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p

/-- Shortest-path distance `d_ℓ(u, v)` induced by vertex lengths `ℓ`. -/
noncomputable def vertexDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (u v : Fin n) : ℝ :=
  sInf { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p }

open Classical in
/-- Finite weak-diameter `β`-separating decomposition of `(Fin n, vertexDist Γ ℓ)` at scale `Δ`. -/
def HasWeakDiamSeparatingDecomp {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ β : ℝ) : Prop :=
  ∃ (M K : ℕ) (p : Fin M → ℝ) (P : Fin M → Fin n → Fin K),
    (∀ ω : Fin M, 0 ≤ p ω) ∧
    (∑ ω : Fin M, p ω = 1) ∧
    (∀ ω : Fin M, ∀ u v : Fin n, P ω u = P ω v →
      Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
    (∀ u v : Fin n, Γ.Reachable u v →
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω) ≤
        (β / Δ) * vertexDist Γ ℓ u v)

/-- A `(σ, τ)`-sparse cover of `(Fin n, vertexDist Γ ℓ)` at scale `Δ`. -/
def HasSparseCover {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ σ : ℝ) (τ : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Finset (Fin n)),
    (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
    (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
      Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / σ → u ∈ C i) ∧
    (∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ C i)).card ≤ τ)

open Classical in
/-- A finite `(α, Δ)`-padded decomposition distribution of `(Fin n, vertexDist Γ ℓ)` with
exponential padding tail `Pr[B(z, γ Δ) ⊆ P(z)] ≥ exp(-α γ)` for `0 ≤ γ ≤ 1 / (2 α)`. -/
def HasPaddedDecomp {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ α : ℝ) : Prop :=
  ∃ (M K : ℕ) (p : Fin M → ℝ) (P : Fin M → Fin n → Fin K),
    (∀ ω : Fin M, 0 ≤ p ω) ∧
    (∑ ω : Fin M, p ω = 1) ∧
    (∀ ω : Fin M, ∀ u v : Fin n, P ω u = P ω v →
      Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
    (∀ z : Fin n, ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / (2 * α) →
      Real.exp (-α * γ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin M =>
        ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ γ * Δ → P ω u = P ω z), p ω)

end Formalgo.Algorithms.GraphSeparators.LLMUnchecked
