import SdpBounds.Proofs.PolygonalCapBoundaryPeriod
import SdpBounds.Proofs.PolygonalCellularEdgePaths

/-!
# Transfer of cap-base periods to the literal ribbon boundary

Every marked cap-base subinterval is identified pointwise with either a
band long side or a square boundary side.  This file transfers the
endpoint-difference integral across those literal quotient equalities.
Zero-length auxiliary square pieces contribute zero.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval BigOperators

namespace SdpBounds
namespace PolygonalRibbonBoundaryPeriod

open Jacobians
open CellIntegralAlgebra
open Multigraph
open PathPrimitiveAlgebra
open PolygonalCapBoundaryPeriod
open PolygonalCellPaths
open PolygonalCellularEdgePaths
open PolygonalSurfaceComponents
open PolygonalSurfaceQuotient
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

/-- The common unit-interval reparameterization of a marked straight
boundary piece. -/
noncomputable def segmentParameterPath
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) :
    Path (segmentZero B d i) (segmentEnd B d i) :=
  convexPath
    (convex_Icc (0 : ℝ) (segmentLength B d i))
    (segmentZero B d i) (segmentEnd B d i)

noncomputable def capSegmentPath
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : Fin 6) :
    Path
      (capBaseSegment B f d i (segmentZero B d i))
      (capBaseSegment B f d i (segmentEnd B d i)) :=
  (segmentParameterPath B d i).map
    (capBaseSegment_isometry B f d i).continuous

noncomputable def bandBoundaryPath
    (B : RibbonBlueprint G)
    (d : G.Dart) :
    Path
      (bandLongBoundary B d (segmentZero B d 0))
      (bandLongBoundary B d (segmentEnd B d 0)) :=
  (segmentParameterPath B d 0).map
    (bandLongBoundary_isometry B d).continuous

noncomputable def squareBoundaryPath
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) :
    Path
      (squareBoundary B d i (segmentZero B d i))
      (squareBoundary B d i (segmentEnd B d i)) :=
  (segmentParameterPath B d i).map
    (squareBoundary_isometry B d i).continuous

theorem dartSource_component
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (d : G.Dart)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    B.rotationSystem.componentOf (G.source d.1) = c :=
  (componentOf_dartVertex_eq_source B.rotationSystem d).symm.trans hd

theorem facePerm_component
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (d : G.Dart)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    B.rotationSystem.componentOf
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d)) = c :=
  (componentOf_facePerm B.rotationSystem d).trans hd

section Period

variable
    {B : RibbonBlueprint G}
    {c : B.rotationSystem.Component}
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]

noncomputable def bandSegmentIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  cellIntegral η
    (convex_bandRectangle B d.1)
    (componentBandPoint B c d.1
      (dartSource_component B c d hd))
    (continuous_componentBandMap B c d.1
      (dartSource_component B c d hd))
    (bandLongBoundary B d (segmentZero B d 0))
    (bandLongBoundary B d (segmentEnd B d 0))

noncomputable def squareSegmentIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) : ℂ :=
  cellIntegral η convex_unitSquare
    (componentSquarePoint B c
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
      (facePerm_component B c d hd))
    (continuous_componentSquareMap B c
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
      (facePerm_component B c d hd))
    (squareBoundary B d i (segmentZero B d i))
    (squareBoundary B d i (segmentEnd B d i))

/-- Integral of a straight literal ribbon-boundary piece. -/
noncomputable def ribbonSegmentIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) : ℂ :=
  if hi : i = 0 then
    bandSegmentIntegral η d hd
  else if hpos : 0 < segmentLength B d i then
    squareSegmentIntegral η d hd i
  else 0

theorem bandSegmentIntegral_eq_cap
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    bandSegmentIntegral η d hd =
      baseSegmentIntegral η f d hd 0 := by
  let pb := bandBoundaryPath B d
  let pc := capSegmentPath B f d 0
  have hb :=
    pathPrimValue_eq_cellIntegral η
      (convex_bandRectangle B (d : G.Dart).1)
      (componentBandPoint B c (d : G.Dart).1
        (dartSource_component B c d hd))
      (continuous_componentBandMap B c (d : G.Dart).1
        (dartSource_component B c d hd)) pb
  have hc :=
    pathPrimValue_eq_cellIntegral η
      (convex_faceTriangle B f d)
      (componentCapPoint B c f d hd)
      (continuous_componentCapMap B c f d hd) pc
  change
    pathPrimValue η
        (pb.map
          (continuous_componentBandMap B c (d : G.Dart).1
            (dartSource_component B c d hd))).extend
        (pb.map
          (continuous_componentBandMap B c (d : G.Dart).1
            (dartSource_component B c d hd))).continuous_extend.continuousOn =
      bandSegmentIntegral η d hd at hb
  change
    pathPrimValue η
        (pc.map
          (continuous_componentCapMap B c f d hd)).extend
        (pc.map
          (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn =
      baseSegmentIntegral η f d hd 0 at hc
  have heq :
      pathPrimValue η
          (pb.map
            (continuous_componentBandMap B c (d : G.Dart).1
              (dartSource_component B c d hd))).extend
          (pb.map
            (continuous_componentBandMap B c (d : G.Dart).1
              (dartSource_component B c d hd))).continuous_extend.continuousOn =
        pathPrimValue η
          (pc.map
            (continuous_componentCapMap B c f d hd)).extend
          (pc.map
            (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn := by
    apply pathPrimValue_congr_Icc
    intro t ht
    rw [Path.extend_apply _ ht, Path.extend_apply _ ht]
    apply Subtype.ext
    exact band_cap_eq B f d
      (segmentParameterPath B d 0 ⟨t, ht⟩)
  exact hb.symm.trans (heq.trans hc)

theorem squareSegmentIntegral_eq_cap
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) (hi : i ≠ 0)
    (hpos : 0 < segmentLength B d i) :
    squareSegmentIntegral η d hd i =
      baseSegmentIntegral η f d hd i := by
  let ps := squareBoundaryPath B d i
  let pc := capSegmentPath B f d i
  have hs :=
    pathPrimValue_eq_cellIntegral η convex_unitSquare
      (componentSquarePoint B c
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd))
      (continuous_componentSquareMap B c
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)) ps
  have hc :=
    pathPrimValue_eq_cellIntegral η
      (convex_faceTriangle B f d)
      (componentCapPoint B c f d hd)
      (continuous_componentCapMap B c f d hd) pc
  change
    pathPrimValue η
        (ps.map
          (continuous_componentSquareMap B c
            (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
            (facePerm_component B c d hd))).extend
        (ps.map
          (continuous_componentSquareMap B c
            (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
            (facePerm_component B c d hd))).continuous_extend.continuousOn =
      squareSegmentIntegral η d hd i at hs
  change
    pathPrimValue η
        (pc.map
          (continuous_componentCapMap B c f d hd)).extend
        (pc.map
          (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn =
      baseSegmentIntegral η f d hd i at hc
  have heq :
      pathPrimValue η
          (ps.map
            (continuous_componentSquareMap B c
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (facePerm_component B c d hd))).extend
          (ps.map
            (continuous_componentSquareMap B c
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (facePerm_component B c d hd))).continuous_extend.continuousOn =
        pathPrimValue η
          (pc.map
            (continuous_componentCapMap B c f d hd)).extend
          (pc.map
            (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn := by
    apply pathPrimValue_congr_Icc
    intro t ht
    rw [Path.extend_apply _ ht, Path.extend_apply _ ht]
    apply Subtype.ext
    exact square_cap_eq B f d i hi hpos
      (segmentParameterPath B d i ⟨t, ht⟩)
  exact hs.symm.trans (heq.trans hc)

theorem baseSegmentIntegral_eq_zero_of_nonpos
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6)
    (hpos : ¬0 < segmentLength B d i) :
    baseSegmentIntegral η f d hd i = 0 := by
  have hzero : segmentLength B d i = 0 :=
    le_antisymm (le_of_not_gt hpos) (segmentLength_nonneg B d i)
  unfold baseSegmentIntegral
  have hp :
      capBaseSegment B f d i (segmentZero B d i) =
        capBaseSegment B f d i (segmentEnd B d i) := by
    congr 2
    apply Subtype.ext
    simpa [segmentZero, segmentEnd] using hzero.symm
  rw [hp, cellIntegral_self]

theorem ribbonSegmentIntegral_eq_cap
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) :
    ribbonSegmentIntegral η d hd i =
      baseSegmentIntegral η f d hd i := by
  unfold ribbonSegmentIntegral
  split_ifs with hi hpos
  · subst i
    exact bandSegmentIntegral_eq_cap η f d hd
  · exact squareSegmentIntegral_eq_cap η f d hd i hi hpos
  · exact (baseSegmentIntegral_eq_zero_of_nonpos
      η f d hd i hpos).symm

/-- All literal ribbon sides around one face have total period zero. -/
theorem sum_ribbonSegmentIntegral_eq_zero
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (hface :
      ∀ d : FaceDart B.rotationSystem f,
        B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (∑ d : FaceDart B.rotationSystem f,
      ∑ i : Fin 6,
        ribbonSegmentIntegral η d (hface d) i) = 0 := by
  classical
  simp_rw [ribbonSegmentIntegral_eq_cap η f]
  simp_rw [sum_baseSegmentIntegral_eq_baseIntegral η f]
  exact sum_baseIntegral_eq_zero η f hface

end Period

end PolygonalRibbonBoundaryPeriod
end SdpBounds
