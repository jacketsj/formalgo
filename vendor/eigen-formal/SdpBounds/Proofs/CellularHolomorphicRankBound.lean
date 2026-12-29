import SdpBounds.Proofs.PathPrimitiveLinearity
import SdpBounds.Proofs.RibbonCellularGenus

/-!
# Holomorphic forms detected by a finite cellular presentation

This file is the abstract analytic--cellular bridge.  A presentation
specifies one continuous path for each oriented graph edge and proves two
literal facts:

* the signed integral around every cellular 2-cell is zero;
* if the edge integrals are a vertex coboundary, every based loop integral
  is zero.

Those facts give an injective complex-linear map from global holomorphic
one-forms to the already computed cellular `H¹`.  Since the latter has
dimension `2 * rotation genus`, the analytic genus is at most twice the
rotation genus.  The factor two is harmless for the universal-constant SDP
bounds and lets this proof use complex cellular cohomology directly.
-/

noncomputable section

open scoped Manifold ContDiff Topology BigOperators

namespace SdpBounds
namespace CellularHolomorphicRankBound

open Jacobians
open Multigraph
open PathPrimitiveLinearity
open RibbonCellComplex
open RibbonCellularGenus

variable {G : Multigraph}

/-- The exact topological and face-integral data needed to compare a
compact Riemann surface with a finite rotation-system cell structure. -/
structure Presentation
    (R : G.RotationSystem)
    (X : Type*)
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  /-- Cellular vertices as points of the surface. -/
  vertexPoint : G.Vertex → X
  /-- A path representing the chosen orientation of each cellular edge. -/
  edgePath :
    ∀ e : G.Edge,
      Path (vertexPoint (G.source e))
        (vertexPoint (G.target e))
  /-- A base point at a cellular vertex. -/
  baseVertex : G.Vertex
  /-- Stokes/primitive telescoping on each 2-cell boundary. -/
  face_integral_zero :
    ∀ (η : HolomorphicOneForms X) (σ : TwoCell R),
      (∑ e,
        ((twoCellEdgeCoeff R σ e : ℤ) : ℂ) *
          pathPrimValue η (edgePath e).extend
            (edgePath e).continuous_extend.continuousOn) = 0
  /-- Cellular approximation, in precisely the form needed for
  injectivity: a vertex-coboundary edge integral has zero integral on
  every loop based at `baseVertex`. -/
  loops_zero_of_edge_coboundary :
    ∀ (η : HolomorphicOneForms X) (φ : G.Vertex → ℂ),
      (∀ e,
        pathPrimValue η (edgePath e).extend
            (edgePath e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e)) →
      ∀ q : Path (vertexPoint baseVertex) (vertexPoint baseVertex),
        pathPrimValue η q.extend
          q.continuous_extend.continuousOn = 0

variable
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {R : G.RotationSystem}

/-- The transpose definition of cellular `d¹` has the expected signed
2-cell boundary formula in each coordinate. -/
theorem coboundaryOne_apply
    (a : G.Edge → ℂ) (σ : TwoCell R) :
    coboundaryOne R a σ =
      ∑ e, a e * (twoCellEdgeCoeff R σ e : ℂ) := by
  classical
  let δ : TwoCell R → ℂ := fun τ => if τ = σ then 1 else 0
  have hdot := dot_coboundaryOne R a δ
  simp_rw [boundaryTwoComplex_eq_sum] at hdot
  simpa [δ, mul_comm] using hdot

/-- Edge integration as a complex-linear cochain-valued map. -/
noncomputable def edgeCochain
    (P : Presentation R X) :
    HolomorphicOneForms X →ₗ[ℂ] (G.Edge → ℂ) where
  toFun η e := pathPrimLinearMap (P.edgePath e) η
  map_add' η θ := by
    funext e
    exact (pathPrimLinearMap (P.edgePath e)).map_add η θ
  map_smul' a η := by
    funext e
    exact (pathPrimLinearMap (P.edgePath e)).map_smul a η

@[simp] theorem edgeCochain_apply
    (P : Presentation R X)
    (η : HolomorphicOneForms X) (e : G.Edge) :
    edgeCochain P η e =
      pathPrimValue η (P.edgePath e).extend
        (P.edgePath e).continuous_extend.continuousOn :=
  rfl

/-- Edge integration is a cellular 1-cocycle because every 2-cell
boundary integral vanishes. -/
theorem edgeCochain_mem_ker
    (P : Presentation R X) (η : HolomorphicOneForms X) :
    edgeCochain P η ∈ LinearMap.ker (coboundaryOne R) := by
  rw [LinearMap.mem_ker]
  funext σ
  rw [Pi.zero_apply, coboundaryOne_apply]
  calc
    (∑ e, edgeCochain P η e *
        (twoCellEdgeCoeff R σ e : ℂ)) =
        ∑ e, ((twoCellEdgeCoeff R σ e : ℤ) : ℂ) *
          pathPrimValue η (P.edgePath e).extend
            (P.edgePath e).continuous_extend.continuousOn := by
      apply Finset.sum_congr rfl
      intro e _
      rw [edgeCochain_apply]
      ring
    _ = 0 := P.face_integral_zero η σ

/-- Edge integration, bundled as a cocycle. -/
noncomputable def cocycleMap
    (P : Presentation R X) :
    HolomorphicOneForms X →ₗ[ℂ]
      LinearMap.ker (coboundaryOne R) :=
  (edgeCochain P).codRestrict
    (LinearMap.ker (coboundaryOne R))
    (fun η => edgeCochain_mem_ker P η)

/-- The cellular cohomology class of a holomorphic one-form. -/
noncomputable def cellularClassMap
    (P : Presentation R X) :
    HolomorphicOneForms X →ₗ[ℂ] CellularHOne R :=
  (Submodule.mkQ
    (LinearMap.range (coboundaryZeroToCycles R))).comp
      (cocycleMap P)

/-- A zero cellular integration class forces the holomorphic form to
vanish. -/
theorem cellularClassMap_injective
    (P : Presentation R X) :
    Function.Injective (cellularClassMap P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro η hη
  have hmem :
      cocycleMap P η ∈
        LinearMap.range (coboundaryZeroToCycles R) := by
    have hk :
        cocycleMap P η ∈
          LinearMap.ker
            (Submodule.mkQ
              (LinearMap.range (coboundaryZeroToCycles R))) := by
      exact hη
    rwa [Submodule.ker_mkQ] at hk
  obtain ⟨φ, hφ⟩ := hmem
  have hedge :
      ∀ e,
        pathPrimValue η (P.edgePath e).extend
            (P.edgePath e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e) := by
    intro e
    have he := congrArg
      (fun z :
        LinearMap.ker (coboundaryOne R) =>
          (z : G.Edge → ℂ) e) hφ
    exact he.symm
  exact
    holomorphicOneForm_eq_zero_of_all_based_loops_zero
      η (P.vertexPoint P.baseVertex)
      (P.loops_zero_of_edge_coboundary η φ hedge)

/-- The analytic genus is bounded by twice the rotation-system genus
whenever the surface has the explicit cellular period presentation. -/
theorem genus_le_two_mul
    (P : Presentation R X) :
    genus X ≤ 2 * R.genus := by
  have hdim :
      Module.finrank ℂ (HolomorphicOneForms X) ≤
        Module.finrank ℂ (CellularHOne R) :=
    LinearMap.finrank_le_finrank_of_injective
      (cellularClassMap_injective P)
  rw [finrank_HolomorphicOneForms_eq_genus,
    finrank_cellularHOne] at hdim
  exact hdim

end CellularHolomorphicRankBound
end SdpBounds
