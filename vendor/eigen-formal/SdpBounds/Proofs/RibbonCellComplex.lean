import SdpBounds.Proofs.FaceCycles

/-!
# Cellular boundary of a rotation-system surface

The capped ribbon surface has one 0-cell per graph vertex, one oriented
1-cell per graph edge, and one 2-cell per face (with an additional spherical
2-cell for each isolated vertex).  This file formalizes the first essential
cellular identity: every face attaching cycle has zero vertex boundary.

The proof is finite.  The face permutation takes the terminal endpoint of
one oriented dart to the initial endpoint of the next, so the two endpoint
sums cancel after reindexing by that permutation.
-/

open scoped BigOperators

namespace SdpBounds
namespace RibbonCellComplex

open Multigraph FaceCycles

variable {G : Multigraph}

/-- The endpoint opposite the vertex represented by a dart. -/
def otherDartVertex (G : Multigraph) (d : G.Dart) : G.Vertex :=
  G.dartVertex (G.reverseDart d)

@[simp] theorem otherDartVertex_false (e : G.Edge) :
    otherDartVertex G (e, false) = G.target e :=
  rfl

@[simp] theorem otherDartVertex_true (e : G.Edge) :
    otherDartVertex G (e, true) = G.source e :=
  rfl

/-- The initial vertex of the next face dart is the terminal vertex of the
current dart. -/
theorem dartVertex_facePerm
    (R : G.RotationSystem) (d : G.Dart) :
    G.dartVertex (facePerm R d) = otherDartVertex G d := by
  have h :=
    R.rotation_vertex (R.rotation.symm (G.reverseDart d))
  rw [R.rotation.apply_symm_apply] at h
  exact h.symm

/-- Darts belonging to a fixed face. -/
abbrev FaceDart (R : G.RotationSystem) (f : R.Face) :=
  {d : G.Dart // R.faceOf d = f}

/-- The face permutation restricted to one of its orbits. -/
def facePermOnFace
    (R : G.RotationSystem) (f : R.Face) :
    FaceDart R f ≃ FaceDart R f where
  toFun d :=
    ⟨facePerm R d, (faceOf_facePerm R d).trans d.property⟩
  invFun d :=
    ⟨(facePerm R).symm d, by
      have h :
          R.faceOf ((facePerm R).symm (d : G.Dart)) =
            R.faceOf d := by
        have hstep :=
          faceOf_facePerm R ((facePerm R).symm (d : G.Dart))
        simpa using hstep.symm
      exact h.trans d.property⟩
  left_inv d := by
    apply Subtype.ext
    exact (facePerm R).symm_apply_apply d
  right_inv d := by
    apply Subtype.ext
    exact (facePerm R).apply_symm_apply d

/-- Signed vertex boundary of the edge traversal represented by a dart. -/
def dartBoundaryCoord
    (G : Multigraph) (d : G.Dart) (v : G.Vertex) : ℤ :=
  (if otherDartVertex G d = v then 1 else 0) -
    if G.dartVertex d = v then 1 else 0

/-- Vertex coordinate of the cellular boundary of a face attaching word. -/
def faceBoundaryCoord
    (R : G.RotationSystem) (f : R.Face) (v : G.Vertex) : ℤ :=
  ∑ d : FaceDart R f, dartBoundaryCoord G d v

/-- Every face attaching word is a 1-cycle: its cellular vertex boundary is
zero in every coordinate. -/
theorem faceBoundaryCoord_eq_zero
    (R : G.RotationSystem) (f : R.Face) (v : G.Vertex) :
    faceBoundaryCoord R f v = 0 := by
  classical
  unfold faceBoundaryCoord dartBoundaryCoord
  rw [Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    (∑ d : FaceDart R f,
        if otherDartVertex G (d : G.Dart) = v then (1 : ℤ) else 0) =
        ∑ d : FaceDart R f,
          if G.dartVertex
              (facePerm R (d : G.Dart)) = v then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      rw [dartVertex_facePerm R d]
    _ =
        ∑ d : FaceDart R f,
          if G.dartVertex (d : G.Dart) = v then (1 : ℤ) else 0 := by
      exact (facePermOnFace R f).sum_comp
        (fun d : FaceDart R f =>
          if G.dartVertex (d : G.Dart) = v then (1 : ℤ) else 0)

/-- The two dart orientations give the usual signed incidence boundary of
the underlying oriented edge. -/
theorem dartBoundaryCoord_edge
    (e : G.Edge) (v : G.Vertex) :
    dartBoundaryCoord G (e, false) v =
        ((if G.target e = v then (1 : ℤ) else 0) -
          (if G.source e = v then 1 else 0)) ∧
      dartBoundaryCoord G (e, true) v =
        -((if G.target e = v then (1 : ℤ) else 0) -
          (if G.source e = v then 1 else 0)) := by
  constructor
  · rfl
  · unfold dartBoundaryCoord
    simp only [otherDartVertex_true, dartVertex]
    by_cases ht : G.target e = v <;>
      by_cases hs : G.source e = v <;>
      simp [ht, hs]

/-- The chosen orientation of an edge has source coefficient `-1` and
target coefficient `+1`. -/
def edgeBoundaryCoord
    (G : Multigraph) (e : G.Edge) (v : G.Vertex) : ℤ :=
  dartBoundaryCoord G (e, false) v

/-- Sign with which an oriented dart traverses its underlying chosen edge. -/
def dartSign (d : G.Dart) : ℤ :=
  if d.2 = false then 1 else -1

/-- Every dart boundary is its orientation sign times the boundary of the
chosen edge orientation. -/
theorem dartBoundaryCoord_eq_sign_mul
    (d : G.Dart) (v : G.Vertex) :
    dartBoundaryCoord G d v =
      dartSign d * edgeBoundaryCoord G d.1 v := by
  rcases d with ⟨e, b⟩
  cases b
  · simp only [dartSign, edgeBoundaryCoord, Bool.false_eq_true,
      if_pos, one_mul]
  · have h := (dartBoundaryCoord_edge (G := G) e v).2
    simp only [dartSign, Bool.true_eq_false, if_false, neg_one_mul,
      edgeBoundaryCoord]
    exact h

/-- Signed number of occurrences of an edge in the attaching cycle of a
face.  Parallel edges remain distinct because the coefficient is indexed by
the actual edge type. -/
def faceEdgeCoeff
    (R : G.RotationSystem) (f : R.Face) (e : G.Edge) : ℤ :=
  ∑ d : FaceDart R f,
    if (d : G.Dart).1 = e then dartSign (d : G.Dart) else 0

/-- Expanding the face attaching word edge by edge recovers its vertex
boundary. -/
theorem sum_faceEdgeCoeff_mul_edgeBoundary
    (R : G.RotationSystem) (f : R.Face) (v : G.Vertex) :
    (∑ e, faceEdgeCoeff R f e * edgeBoundaryCoord G e v) =
      faceBoundaryCoord R f v := by
  classical
  unfold faceEdgeCoeff faceBoundaryCoord
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  calc
    (∑ e,
        (if (d : G.Dart).1 = e then dartSign (d : G.Dart) else 0) *
          edgeBoundaryCoord G e v) =
        dartSign (d : G.Dart) *
          edgeBoundaryCoord G (d : G.Dart).1 v := by
      simp
    _ = dartBoundaryCoord G (d : G.Dart) v := by
      rw [dartBoundaryCoord_eq_sign_mul]

/-- Isolated vertices contribute the additional spherical 2-cells needed
for the Euler formula in the rotation-system certificate. -/
abbrev IsolatedVertex (G : Multigraph) :=
  {v : G.Vertex // G.IsIsolated v}

noncomputable instance isolatedVertexFintype (G : Multigraph) :
    Fintype (IsolatedVertex G) :=
  Fintype.ofFinite _

/-- The 2-cells of the capped rotation-system surface: one disk for each
face orbit and one sphere cap for each isolated vertex. -/
abbrev TwoCell (R : G.RotationSystem) :=
  R.Face ⊕ IsolatedVertex G

/-- The signed coefficient of an edge in the boundary of a 2-cell.
An isolated-vertex 2-cell has empty attaching word. -/
def twoCellEdgeCoeff
    (R : G.RotationSystem) (σ : TwoCell R) (e : G.Edge) : ℤ :=
  match σ with
  | Sum.inl f => faceEdgeCoeff R f e
  | Sum.inr _ => 0

/-- Cellular 1-boundary of an integral edge chain. -/
def boundaryOne
    (c : G.Edge → ℤ) : G.Vertex → ℤ :=
  fun v => ∑ e, c e * edgeBoundaryCoord G e v

/-- Cellular 2-boundary of an integral 2-chain. -/
noncomputable def boundaryTwo
    (R : G.RotationSystem) (c : TwoCell R → ℤ) : G.Edge → ℤ :=
  fun e => ∑ σ, c σ * twoCellEdgeCoeff R σ e

/-- The boundary of each individual 2-cell has zero 1-boundary. -/
theorem sum_twoCellEdgeCoeff_mul_edgeBoundary_eq_zero
    (R : G.RotationSystem) (σ : TwoCell R) (v : G.Vertex) :
    (∑ e, twoCellEdgeCoeff R σ e * edgeBoundaryCoord G e v) = 0 := by
  cases σ with
  | inl f =>
      rw [show
        (∑ e, twoCellEdgeCoeff R (Sum.inl f) e *
          edgeBoundaryCoord G e v) =
          faceBoundaryCoord R f v by
            simpa only [twoCellEdgeCoeff] using
              sum_faceEdgeCoeff_mul_edgeBoundary R f v]
      exact faceBoundaryCoord_eq_zero R f v
  | inr v =>
      simp [twoCellEdgeCoeff]

/-- The cellular identity `∂₁ ∘ ∂₂ = 0` for every integral 2-chain. -/
theorem boundaryOne_boundaryTwo
    (R : G.RotationSystem) (c : TwoCell R → ℤ) :
    boundaryOne (boundaryTwo R c) = 0 := by
  classical
  funext v
  unfold boundaryOne boundaryTwo
  simp only [Pi.zero_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ σ, ∑ e,
        c σ * twoCellEdgeCoeff R σ e *
          edgeBoundaryCoord G e v) =
        ∑ σ, c σ *
          (∑ e, twoCellEdgeCoeff R σ e *
            edgeBoundaryCoord G e v) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      rw [sum_twoCellEdgeCoeff_mul_edgeBoundary_eq_zero]
      simp

/-- The finite 2-cell count is exactly the face count plus the number of
isolated vertices recorded in `RotationSystem.euler`. -/
theorem card_twoCell (R : G.RotationSystem) :
    Fintype.card (TwoCell R) =
      Fintype.card R.Face + G.isolatedCount := by
  classical
  rw [Fintype.card_sum]
  rfl

/-- The Euler identity in the rotation-system certificate is literally the
Euler characteristic of the finite cellular chain groups above. -/
theorem cellular_euler (R : G.RotationSystem) :
    (Fintype.card G.Vertex : ℤ) - Fintype.card G.Edge +
        Fintype.card (TwoCell R) =
      2 * Fintype.card R.Component - 2 * R.genus := by
  rw [card_twoCell]
  exact R.euler

end RibbonCellComplex
end SdpBounds
