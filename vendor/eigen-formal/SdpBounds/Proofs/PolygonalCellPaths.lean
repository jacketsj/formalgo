import SdpBounds.Proofs.PathPrimitiveAlgebra
import SdpBounds.Proofs.PolygonalRawConvexity
import Mathlib.Topology.Homotopy.Affine

/-!
# Canonical paths and homotopies inside the closed polygonal cells

Every raw cell used in the polygonal surface is a closed convex subset of
a real vector space.  This file records the resulting affine paths before
and after passage to the quotient.  More importantly, two paths in the
same cell with the same endpoints are homotopic relative to those
endpoints.  Primitive-continuation integrals of holomorphic one-forms
therefore depend only on the endpoints inside a cell.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval

namespace SdpBounds
namespace PolygonalCellPaths

open Jacobians
open PathPrimitiveAlgebra
open PolygonalSurfaceQuotient
open RibbonCellComplex

variable {G : Multigraph}

section Convex

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E}

/-- The affine segment between two points of a convex subtype. -/
noncomputable def convexPath
    (hs : Convex ℝ s) (p q : s) : Path p q where
  toFun t :=
    ⟨AffineMap.lineMap p.1 q.1 (t : ℝ),
      hs.lineMap_mem p.2 q.2 t.2⟩
  source' := by
    apply Subtype.ext
    simp
  target' := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

@[simp] theorem convexPath_apply
    (hs : Convex ℝ s) (p q : s) (t : unitInterval) :
    (convexPath hs p q t : E) =
      AffineMap.lineMap p.1 q.1 (t : ℝ) :=
  rfl

/-- Pointwise affine interpolation gives an endpoint-fixed homotopy
between any two paths in the same convex subtype. -/
noncomputable def convexPathHomotopy
    (hs : Convex ℝ s) {p q : s}
    (a b : Path p q) : a.Homotopy b where
  toFun z :=
    ⟨AffineMap.lineMap (a z.2).1 (b z.2).1 (z.1 : ℝ),
      hs.lineMap_mem (a z.2).2 (b z.2).2 z.1.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left t := by
    apply Subtype.ext
    simp
  map_one_left t := by
    apply Subtype.ext
    simp
  prop' t u hu := by
    rcases hu with rfl | hu
    · apply Subtype.ext
      simp
    · rw [Set.mem_singleton_iff] at hu
      subst u
      apply Subtype.ext
      simp

theorem convexPaths_homotopic
    (hs : Convex ℝ s) {p q : s}
    (a b : Path p q) :
    Path.Homotopic a b :=
  ⟨convexPathHomotopy hs a b⟩

/-- Mapping two paths out of a convex cell preserves their canonical
endpoint-fixed homotopy. -/
theorem mapped_convexPaths_homotopic
    {Y : Type*} [TopologicalSpace Y]
    (hs : Convex ℝ s) {p q : s}
    (a b : Path p q) (F : s → Y) (hF : Continuous F) :
    Path.Homotopic (a.map hF) (b.map hF) :=
  (convexPaths_homotopic hs a b).map ⟨F, hF⟩

end Convex

/-! ## Convexity of the four cell models -/

theorem convex_unitSquare :
    Convex ℝ
      {p : ℝ × ℝ | RibbonBandGluing.InUnitSquare p} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  change
    0 ≤ a * p.1 + b * q.1 ∧
      a * p.1 + b * q.1 ≤ 1 ∧
      0 ≤ a * p.2 + b * q.2 ∧
      a * p.2 + b * q.2 ≤ 1
  constructor
  · positivity
  constructor
  · nlinarith
  constructor
  · positivity
  · nlinarith

theorem convex_bandRectangle
    (B : RibbonBlueprint G) (e : G.Edge) :
    Convex ℝ
      {p : ℝ × ℝ |
        RibbonBandGluing.InBandRectangle B e p} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  change
    0 ≤ a * p.1 + b * q.1 ∧
      a * p.1 + b * q.1 ≤ 1 ∧
      0 ≤ a * p.2 + b * q.2 ∧
      a * p.2 + b * q.2 ≤ B.width e
  constructor
  · positivity
  constructor
  · nlinarith
  constructor
  · positivity
  · nlinarith

theorem convex_faceTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Convex ℝ
      (convexHull ℝ
        (CapMetricGluing.vertexSet
          (RibbonBoundaryGeometry.capRadius B f)
          (RibbonBoundaryGeometry.faceStepLength B d))) :=
  convex_convexHull ℝ _

/-! ## Paths in the quotient cells -/

noncomputable def squarePath
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p q : RibbonBandGluing.UnitSquareCell) :
    Path (squareMap B v p) (squareMap B v q) :=
  (convexPath convex_unitSquare p q).map
    (continuous_squareMap B v)

noncomputable def bandPath
    (B : RibbonBlueprint G) (e : G.Edge)
    (p q : RibbonBandGluing.BandRectangleCell B e) :
    Path (bandMap B e p) (bandMap B e q) :=
  (convexPath (convex_bandRectangle B e) p q).map
    (continuous_bandMap B e)

noncomputable def capTrianglePath
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p q : CapMetricGluing.FaceTriangle B f d) :
    Path (capTriangleMap B f d p) (capTriangleMap B f d q) :=
  (convexPath (convex_faceTriangle B f d) p q).map
    (continuous_capTriangleMap B f d)

noncomputable def isolatedCapPath
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (p q : RibbonBandGluing.UnitSquareCell) :
    Path (isolatedCapMap B v p) (isolatedCapMap B v q) :=
  (convexPath convex_unitSquare p q).map
    (continuous_isolatedCapMap B v)

/-! ## Endpoint-only dependence of cell integrals -/

section Integral

variable
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

/-- Holomorphic-form integration along two mapped paths in a convex cell
agrees whenever the paths have the same endpoints. -/
theorem pathPrimValue_mapped_convexPaths_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {p q : s}
    (a b : Path p q) (F : s → X) (hF : Continuous F)
    (η : HolomorphicOneForms X) :
    pathPrimValue η (a.map hF).extend
        (a.map hF).continuous_extend.continuousOn =
      pathPrimValue η (b.map hF).extend
        (b.map hF).continuous_extend.continuousOn :=
  pathPrimValue_eq_of_homotopic η
    (mapped_convexPaths_homotopic hs a b F hF)

end Integral

end PolygonalCellPaths
end SdpBounds
