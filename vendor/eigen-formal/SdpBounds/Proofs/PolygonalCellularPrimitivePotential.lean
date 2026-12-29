import SdpBounds.Proofs.PolygonalCellularFacePeriod

/-!
# Cellwise primitive potentials on the polygonal surface

Assume that the integrals of a holomorphic one-form on the chosen cellular
edge paths are a vertex coboundary.  This file constructs the corresponding
endpoint potential on each closed polygonal cell.  The normalizations are
literal:

* a square is normalized at its centre by the vertex potential;
* a band is normalized at the midpoint of its source attachment;
* a cap triangle is normalized at the left endpoint of its base.

The ensuing lemmas prove that these normalizations agree on every generating
boundary identification.  Thus the cellwise potential descends to the actual
polygonal quotient.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval BigOperators

namespace SdpBounds
namespace PolygonalCellularPrimitivePotential

open Jacobians
open CellIntegralAlgebra
open Multigraph
open PathPrimitiveAlgebra
open PolygonalCapBoundaryPeriod
open PolygonalCellPaths
open PolygonalCellularEdgePaths
open PolygonalCellularFacePeriod
open PolygonalCellularVertexPaths
open PolygonalRibbonBoundaryPeriod
open PolygonalSurfaceComponents
open PolygonalSurfaceQuotient
open RibbonBoundaryGeometry
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}
variable
    {B : RibbonBlueprint G}
    {c : B.rotationSystem.Component}
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]

/-- The primitive potential on a vertex square, normalized by `φ` at its
centre. -/
noncomputable def squarePotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p : RibbonBandGluing.UnitSquareCell) : ℂ :=
  φ v +
    squareCellIntegral η v hv
      PolygonalSurfaceComponents.squareCenter p

/-- The primitive potential on an edge band, normalized at the midpoint of
the source attachment. -/
noncomputable def bandPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p : RibbonBandGluing.BandRectangleCell B e) : ℂ :=
  φ (G.source e) +
    squareCellIntegral η (G.source e) he
      PolygonalSurfaceComponents.squareCenter
      (RibbonBandGluing.squareAttach B (e, false)
        (attachmentMidpoint B (e, false))) +
    bandCellIntegral η e he
      (RibbonBandGluing.bandAttach B (e, false)
        (attachmentMidpoint B (e, false))) p

/-- The primitive potential on a cap triangle, normalized at the left
endpoint of its base by the adjacent band potential. -/
noncomputable def capPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (p : CapMetricGluing.FaceTriangle B f d) : ℂ :=
  bandPotential η φ (d : G.Dart).1
      (dartSource_component B c d hd)
      (bandLongBoundary B d (segmentZero B d 0)) +
    cellIntegral η (convex_faceTriangle B f d)
      (componentCapPoint B c f d hd)
      (continuous_componentCapMap B c f d hd)
      (leftPoint B f d) p

/-- Difference of square potentials is the canonical cell integral. -/
theorem squarePotential_sub
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p q : RibbonBandGluing.UnitSquareCell) :
    squarePotential η φ v hv q -
        squarePotential η φ v hv p =
      squareCellIntegral η v hv p q := by
  have h := cellIntegral_sub η convex_unitSquare
    (componentSquarePoint B c v hv)
    (continuous_componentSquareMap B c v hv)
    PolygonalSurfaceComponents.squareCenter p q
  change
    squareCellIntegral η v hv p q =
      squareCellIntegral η v hv
          PolygonalSurfaceComponents.squareCenter q -
        squareCellIntegral η v hv
          PolygonalSurfaceComponents.squareCenter p at h
  unfold squarePotential
  rw [h]
  ring

/-- Difference of band potentials is the canonical cell integral. -/
theorem bandPotential_sub
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p q : RibbonBandGluing.BandRectangleCell B e) :
    bandPotential η φ e he q -
        bandPotential η φ e he p =
      bandCellIntegral η e he p q := by
  have h := cellIntegral_sub η (convex_bandRectangle B e)
    (componentBandPoint B c e he)
    (continuous_componentBandMap B c e he)
    (RibbonBandGluing.bandAttach B (e, false)
      (attachmentMidpoint B (e, false))) p q
  change
    bandCellIntegral η e he p q =
      bandCellIntegral η e he
          (RibbonBandGluing.bandAttach B (e, false)
            (attachmentMidpoint B (e, false))) q -
        bandCellIntegral η e he
          (RibbonBandGluing.bandAttach B (e, false)
            (attachmentMidpoint B (e, false))) p at h
  unfold bandPotential
  rw [h]
  ring

/-- Difference of cap-triangle potentials is the canonical cell integral. -/
theorem capPotential_sub
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (p q : CapMetricGluing.FaceTriangle B f d) :
    capPotential η φ f d hd q -
        capPotential η φ f d hd p =
      cellIntegral η (convex_faceTriangle B f d)
        (componentCapPoint B c f d hd)
        (continuous_componentCapMap B c f d hd) p q := by
  have h := cellIntegral_sub η (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (leftPoint B f d) p q
  unfold capPotential
  rw [h]
  ring

/-- Square and band potentials agree at every point of a short attachment
side.  For the target side this is precisely where the cellular
coboundary equation for the edge is used. -/
theorem squarePotential_eq_bandPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : RibbonBandGluing.AttachmentParam B d) :
    squarePotential η φ (G.dartVertex d) hd
        (RibbonBandGluing.squareAttach B d t) =
      bandPotential η φ d.1
        (dartSource_component B c d hd)
        (RibbonBandGluing.bandAttach B d t) := by
  rcases d with ⟨e, b⟩
  cases b
  · have hs :=
      cellIntegral_add η convex_unitSquare
        (componentSquarePoint B c (G.source e) hd)
        (continuous_componentSquareMap B c (G.source e) hd)
        PolygonalSurfaceComponents.squareCenter
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.squareAttach B (e, false) t)
    have hseam :=
      squareAttachmentIntegral_eq_bandAttachmentIntegral
        η (e, false) hd
        (attachmentMidpoint B (e, false)) t
    change
      squareCellIntegral η (G.source e) hd
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, false)
              (attachmentMidpoint B (e, false))) +
          squareCellIntegral η (G.source e) hd
            (RibbonBandGluing.squareAttach B (e, false)
              (attachmentMidpoint B (e, false)))
            (RibbonBandGluing.squareAttach B (e, false) t) =
        squareCellIntegral η (G.source e) hd
          PolygonalSurfaceComponents.squareCenter
          (RibbonBandGluing.squareAttach B (e, false) t) at hs
    change
      squareCellIntegral η (G.source e) hd
          (RibbonBandGluing.squareAttach B (e, false)
            (attachmentMidpoint B (e, false)))
          (RibbonBandGluing.squareAttach B (e, false) t) =
        bandCellIntegral η e hd
          (RibbonBandGluing.bandAttach B (e, false)
            (attachmentMidpoint B (e, false)))
          (RibbonBandGluing.bandAttach B (e, false) t) at hseam
    unfold squarePotential bandPotential
    change
      φ (G.source e) +
          squareCellIntegral η (G.source e) hd
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, false) t) =
        φ (G.source e) +
            squareCellIntegral η (G.source e) hd
              PolygonalSurfaceComponents.squareCenter
              (RibbonBandGluing.squareAttach B (e, false)
                (attachmentMidpoint B (e, false))) +
          bandCellIntegral η e hd
            (RibbonBandGluing.bandAttach B (e, false)
              (attachmentMidpoint B (e, false)))
            (RibbonBandGluing.bandAttach B (e, false) t)
    rw [← hs, hseam]
    ring
  · let he :
        B.rotationSystem.componentOf (G.source e) = c :=
      (B.rotationSystem.component_sound e).trans hd
    have hedge' :
        pathPrimValue η
            (PolygonalCellularEdgePaths.edgePath B c e he).extend
            (PolygonalCellularEdgePaths.edgePath B c e he).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e) := by
      rw [← totalEdgePath_integral_of_mem η e he]
      exact hedge e
    have hdecomp :=
      edgePath_integral_eq_three_cells η e he
    rw [hedge'] at hdecomp
    have hband :=
      cellIntegral_add η (convex_bandRectangle B e)
        (componentBandPoint B c e he)
        (continuous_componentBandMap B c e he)
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        (RibbonBandGluing.bandAttach B (e, true) t)
    have hsquare :=
      cellIntegral_add η convex_unitSquare
        (componentSquarePoint B c (G.target e) hd)
        (continuous_componentSquareMap B c (G.target e) hd)
        PolygonalSurfaceComponents.squareCenter
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        (RibbonBandGluing.squareAttach B (e, true) t)
    have hsym :=
      cellIntegral_symm η convex_unitSquare
        (componentSquarePoint B c (G.target e) hd)
        (continuous_componentSquareMap B c (G.target e) hd)
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        PolygonalSurfaceComponents.squareCenter
    have hseam :=
      squareAttachmentIntegral_eq_bandAttachmentIntegral
        η (e, true) hd
        (attachmentMidpoint B (e, true)) t
    change
      bandCellIntegral η e he
            (RibbonBandGluing.bandAttach B (e, false)
              (attachmentMidpoint B (e, false)))
            (RibbonBandGluing.bandAttach B (e, true)
              (attachmentMidpoint B (e, true))) +
          bandCellIntegral η e he
            (RibbonBandGluing.bandAttach B (e, true)
              (attachmentMidpoint B (e, true)))
            (RibbonBandGluing.bandAttach B (e, true) t) =
        bandCellIntegral η e he
          (RibbonBandGluing.bandAttach B (e, false)
            (attachmentMidpoint B (e, false)))
          (RibbonBandGluing.bandAttach B (e, true) t) at hband
    change
      squareCellIntegral η (G.target e) hd
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, true)
              (attachmentMidpoint B (e, true))) +
          squareCellIntegral η (G.target e) hd
            (RibbonBandGluing.squareAttach B (e, true)
              (attachmentMidpoint B (e, true)))
            (RibbonBandGluing.squareAttach B (e, true) t) =
        squareCellIntegral η (G.target e) hd
          PolygonalSurfaceComponents.squareCenter
          (RibbonBandGluing.squareAttach B (e, true) t) at hsquare
    change
      squareCellIntegral η (G.target e) hd
          PolygonalSurfaceComponents.squareCenter
          (RibbonBandGluing.squareAttach B (e, true)
            (attachmentMidpoint B (e, true))) =
        -squareCellIntegral η (G.target e) hd
          (RibbonBandGluing.squareAttach B (e, true)
            (attachmentMidpoint B (e, true)))
          PolygonalSurfaceComponents.squareCenter at hsym
    change
      squareCellIntegral η (G.target e) hd
          (RibbonBandGluing.squareAttach B (e, true)
            (attachmentMidpoint B (e, true)))
          (RibbonBandGluing.squareAttach B (e, true) t) =
        bandCellIntegral η e he
          (RibbonBandGluing.bandAttach B (e, true)
            (attachmentMidpoint B (e, true)))
          (RibbonBandGluing.bandAttach B (e, true) t) at hseam
    unfold squarePotential bandPotential
    change
      φ (G.target e) +
          squareCellIntegral η (G.target e) hd
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, true) t) =
        φ (G.source e) +
            squareCellIntegral η (G.source e) he
              PolygonalSurfaceComponents.squareCenter
              (RibbonBandGluing.squareAttach B (e, false)
                (attachmentMidpoint B (e, false))) +
          bandCellIntegral η e he
            (RibbonBandGluing.bandAttach B (e, false)
              (attachmentMidpoint B (e, false)))
            (RibbonBandGluing.bandAttach B (e, true) t)
    calc
      φ (G.target e) +
            squareCellIntegral η (G.target e) hd
              PolygonalSurfaceComponents.squareCenter
              (RibbonBandGluing.squareAttach B (e, true) t) =
          φ (G.target e) +
            (squareCellIntegral η (G.target e) hd
                PolygonalSurfaceComponents.squareCenter
                (RibbonBandGluing.squareAttach B (e, true)
                  (attachmentMidpoint B (e, true))) +
              squareCellIntegral η (G.target e) hd
                (RibbonBandGluing.squareAttach B (e, true)
                  (attachmentMidpoint B (e, true)))
                (RibbonBandGluing.squareAttach B (e, true) t)) := by
            rw [hsquare]
      _ =
          φ (G.target e) +
            (-squareCellIntegral η (G.target e) hd
                (RibbonBandGluing.squareAttach B (e, true)
                  (attachmentMidpoint B (e, true)))
                PolygonalSurfaceComponents.squareCenter +
              squareCellIntegral η (G.target e) hd
                (RibbonBandGluing.squareAttach B (e, true)
                  (attachmentMidpoint B (e, true)))
                (RibbonBandGluing.squareAttach B (e, true) t)) := by
            rw [hsym]
      _ =
          φ (G.source e) +
              squareCellIntegral η (G.source e) he
                PolygonalSurfaceComponents.squareCenter
                (RibbonBandGluing.squareAttach B (e, false)
                  (attachmentMidpoint B (e, false))) +
            (bandCellIntegral η e he
                (RibbonBandGluing.bandAttach B (e, false)
                  (attachmentMidpoint B (e, false)))
                (RibbonBandGluing.bandAttach B (e, true)
                  (attachmentMidpoint B (e, true))) +
              squareCellIntegral η (G.target e) hd
                (RibbonBandGluing.squareAttach B (e, true)
                  (attachmentMidpoint B (e, true)))
                (RibbonBandGluing.squareAttach B (e, true) t)) := by
            linear_combination hdecomp
      _ =
          φ (G.source e) +
              squareCellIntegral η (G.source e) he
                PolygonalSurfaceComponents.squareCenter
                (RibbonBandGluing.squareAttach B (e, false)
                  (attachmentMidpoint B (e, false))) +
            (bandCellIntegral η e he
                (RibbonBandGluing.bandAttach B (e, false)
                  (attachmentMidpoint B (e, false)))
                (RibbonBandGluing.bandAttach B (e, true)
                  (attachmentMidpoint B (e, true))) +
              bandCellIntegral η e he
                (RibbonBandGluing.bandAttach B (e, true)
                  (attachmentMidpoint B (e, true)))
                (RibbonBandGluing.bandAttach B (e, true) t)) := by
            rw [hseam]
      _ =
          φ (G.source e) +
              squareCellIntegral η (G.source e) he
                PolygonalSurfaceComponents.squareCenter
                (RibbonBandGluing.squareAttach B (e, false)
                  (attachmentMidpoint B (e, false))) +
            bandCellIntegral η e he
              (RibbonBandGluing.bandAttach B (e, false)
                (attachmentMidpoint B (e, false)))
              (RibbonBandGluing.bandAttach B (e, true) t) := by
            rw [hband]

/-! ## Partial boundary integrals -/

/-- Affine reparameterization from the beginning of a marked boundary
segment to an arbitrary point of that segment. -/
noncomputable def partialSegmentParameterPath
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6)
    (t : SegmentParam B d i) :
    Path (segmentZero B d i) t :=
  convexPath
    (convex_Icc (0 : ℝ) (segmentLength B d i))
    (segmentZero B d i) t

/-- Integral along the initial part of a cap-base segment. -/
noncomputable def capPartialIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) (t : SegmentParam B d i) : ℂ :=
  cellIntegral η (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (capBaseSegment B f d i (segmentZero B d i))
    (capBaseSegment B f d i t)

/-- Integral along the initial part of the band-side face segment. -/
noncomputable def bandPartialIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : SegmentParam B d 0) : ℂ :=
  bandCellIntegral η d.1
    (dartSource_component B c d hd)
    (bandLongBoundary B d (segmentZero B d 0))
    (bandLongBoundary B d t)

/-- Integral along the initial part of an auxiliary square-side segment. -/
noncomputable def squarePartialIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) (t : SegmentParam B d i) : ℂ :=
  squareCellIntegral η
    (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
    (facePerm_component B c d hd)
    (squareBoundary B d i (segmentZero B d i))
    (squareBoundary B d i t)

/-- Literal band--cap gluing identifies every partial segment integral. -/
theorem bandPartialIntegral_eq_cap
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : SegmentParam B d 0) :
    bandPartialIntegral η d hd t =
      capPartialIntegral η f d hd 0 t := by
  let a := partialSegmentParameterPath B d 0 t
  let pb :=
    a.map (bandLongBoundary_isometry B d).continuous
  let pc :=
    a.map (capBaseSegment_isometry B f d 0).continuous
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
      bandPartialIntegral η d hd t at hb
  change
    pathPrimValue η
        (pc.map
          (continuous_componentCapMap B c f d hd)).extend
        (pc.map
          (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn =
      capPartialIntegral η f d hd 0 t at hc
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
    intro r hr
    rw [Path.extend_apply _ hr, Path.extend_apply _ hr]
    apply Subtype.ext
    exact band_cap_eq B f d (a ⟨r, hr⟩)
  exact hb.symm.trans (heq.trans hc)

/-- Literal square--cap gluing identifies every partial segment integral. -/
theorem squarePartialIntegral_eq_cap
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) (hi : i ≠ 0)
    (hpos : 0 < segmentLength B d i)
    (t : SegmentParam B d i) :
    squarePartialIntegral η d hd i t =
      capPartialIntegral η f d hd i t := by
  let a := partialSegmentParameterPath B d i t
  let ps :=
    a.map (squareBoundary_isometry B d i).continuous
  let pc :=
    a.map (capBaseSegment_isometry B f d i).continuous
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
      squarePartialIntegral η d hd i t at hs
  change
    pathPrimValue η
        (pc.map
          (continuous_componentCapMap B c f d hd)).extend
        (pc.map
          (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn =
      capPartialIntegral η f d hd i t at hc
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
    intro r hr
    rw [Path.extend_apply _ hr, Path.extend_apply _ hr]
    apply Subtype.ext
    exact square_cap_eq B f d i hi hpos (a ⟨r, hr⟩)
  exact hs.symm.trans (heq.trans hc)

/-- The left endpoint of the complete triangle base is the beginning of
its segment numbered zero. -/
theorem capBaseSegment_zero_start
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    capBaseSegment B f d 0 (segmentZero B d 0) =
      leftPoint B f d := by
  rw [capBaseSegment_zero_eq_basePoint,
    segmentStartParam_zero, basePoint_zero_eq_leftPoint]

/-- Cap and band potentials agree at every point of the band--cap seam. -/
theorem capPotential_eq_bandPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : SegmentParam B d 0) :
    capPotential η φ f d hd
        (capBaseSegment B f d 0 t) =
      bandPotential η φ (d : G.Dart).1
        (dartSource_component B c d hd)
        (bandLongBoundary B d t) := by
  have hcap :=
    capPotential_sub η φ f d hd
      (leftPoint B f d)
      (capBaseSegment B f d 0 t)
  have hband :=
    bandPotential_sub η φ (d : G.Dart).1
      (dartSource_component B c d hd)
      (bandLongBoundary B d (segmentZero B d 0))
      (bandLongBoundary B d t)
  rw [← capBaseSegment_zero_start B f d] at hcap
  change
    capPotential η φ f d hd
          (capBaseSegment B f d 0 t) -
        capPotential η φ f d hd
          (capBaseSegment B f d 0 (segmentZero B d 0)) =
      capPartialIntegral η f d hd 0 t at hcap
  change
    bandPotential η φ (d : G.Dart).1
          (dartSource_component B c d hd)
          (bandLongBoundary B d t) -
        bandPotential η φ (d : G.Dart).1
          (dartSource_component B c d hd)
          (bandLongBoundary B d (segmentZero B d 0)) =
      bandPartialIntegral η d hd t at hband
  have hanchor :
      capPotential η φ f d hd
          (capBaseSegment B f d 0 (segmentZero B d 0)) =
        bandPotential η φ (d : G.Dart).1
          (dartSource_component B c d hd)
          (bandLongBoundary B d (segmentZero B d 0)) := by
    rw [capBaseSegment_zero_start]
    unfold capPotential
    rw [cellIntegral_self, add_zero]
  rw [bandPartialIntegral_eq_cap η f d hd t] at hband
  linear_combination hcap - hband + hanchor

/-! ## Square--cap compatibility -/

/-- Consecutive marked intervals on a cap base have the same endpoint. -/
theorem capBaseSegment_end_eq_next_zero
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : Fin 5) :
    capBaseSegment B f d i.castSucc
        (segmentEnd B d i.castSucc) =
      capBaseSegment B f d i.succ
        (segmentZero B d i.succ) := by
  rw [capBaseSegment_end_eq_basePoint,
    capBaseSegment_zero_eq_basePoint,
    segmentEndParam_eq_next]

/-- The auxiliary square intervals numbered `1` through `5` are a
consecutive subdivision of one square-boundary arc. -/
theorem squareBoundary_end_eq_next_zero
    (B : RibbonBlueprint G)
    (d : G.Dart)
    (i : Fin 5) (hi : i ≠ 0)
    (hwrap : ¬successorEnd B d ≤ incomingStart B d) :
    squareBoundary B d i.castSucc
        (segmentEnd B d i.castSucc) =
      squareBoundary B d i.succ
        (segmentZero B d i.succ) := by
  fin_cases i
  · contradiction
  all_goals
    apply Subtype.ext
    apply Prod.ext
    all_goals
      simp [squareBoundary, squareBoundaryPoint,
        segmentEnd, segmentZero, segmentLength, hwrap] <;>
        ring

/-- Component membership at the dart on the far short side of a band. -/
theorem reverseDart_component
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    B.rotationSystem.componentOf
        (G.dartVertex (G.reverseDart d)) = c := by
  rcases d with ⟨e, b⟩
  cases b
  · exact (B.rotationSystem.component_sound e).symm.trans hd
  · exact (B.rotationSystem.component_sound e).trans hd

/-- At the beginning of square segment `1`, the cap normalization agrees
with the square potential. -/
theorem capPotential_eq_squarePotential_segmentOne_start
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    capPotential η φ f d hd
        (capBaseSegment B f d 1 (segmentZero B d 1)) =
      squarePotential η φ
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)
        (squareBoundary B d 1 (segmentZero B d 1)) := by
  have hcap :=
    capPotential_eq_bandPotential η φ f d hd
      (segmentEnd B d 0)
  have h01 :=
    capBaseSegment_end_eq_next_zero B f d (0 : Fin 5)
  change
    capBaseSegment B f d 0 (segmentEnd B d 0) =
      capBaseSegment B f d 1 (segmentZero B d 1) at h01
  rw [h01, bandLongBoundary_end] at hcap
  have hrev :
      B.rotationSystem.componentOf
          (G.dartVertex (G.reverseDart d)) = c :=
    reverseDart_component B c d hd
  have hsquare :=
    squarePotential_eq_bandPotential η φ hedge
      (G.reverseDart d) hrev
      (attachmentZero B (G.reverseDart d))
  have hvertex :
      G.dartVertex (G.reverseDart d) =
        G.dartVertex
          (FaceCycles.facePerm B.rotationSystem d) := by
    change otherDartVertex G d =
      G.dartVertex (FaceCycles.facePerm B.rotationSystem d)
    exact
      (RibbonCellComplex.dartVertex_facePerm
        B.rotationSystem d).symm
  calc
    capPotential η φ f d hd
          (capBaseSegment B f d 1 (segmentZero B d 1)) =
        bandPotential η φ (d : G.Dart).1
          (dartSource_component B c d hd)
          (RibbonBandGluing.bandAttach B (G.reverseDart d)
            (attachmentZero B (G.reverseDart d))) := hcap
    _ =
        squarePotential η φ
          (G.dartVertex (G.reverseDart d)) hrev
          (RibbonBandGluing.squareAttach B (G.reverseDart d)
            (attachmentZero B (G.reverseDart d))) := hsquare.symm
    _ =
        squarePotential η φ
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (facePerm_component B c d hd)
          (squareBoundary B d 1 (segmentZero B d 1)) := by
      simpa only [← hvertex, squareBoundary_one_zero]

/-- If cap and square potentials agree at the beginning of a positive
square segment, they agree at every point of that segment.  Degenerate
segments are handled as literal one-point intervals. -/
theorem capPotential_eq_squarePotential_of_start
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) (hi : i ≠ 0)
    (hstart :
      capPotential η φ f d hd
          (capBaseSegment B f d i (segmentZero B d i)) =
        squarePotential η φ
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (facePerm_component B c d hd)
          (squareBoundary B d i (segmentZero B d i)))
    (t : SegmentParam B d i) :
    capPotential η φ f d hd
        (capBaseSegment B f d i t) =
      squarePotential η φ
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)
        (squareBoundary B d i t) := by
  by_cases hpos : 0 < segmentLength B d i
  · have hcap :=
      capPotential_sub η φ f d hd
        (capBaseSegment B f d i (segmentZero B d i))
        (capBaseSegment B f d i t)
    have hsquare :=
      squarePotential_sub η φ
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)
        (squareBoundary B d i (segmentZero B d i))
        (squareBoundary B d i t)
    change
      capPotential η φ f d hd
            (capBaseSegment B f d i t) -
          capPotential η φ f d hd
            (capBaseSegment B f d i (segmentZero B d i)) =
        capPartialIntegral η f d hd i t at hcap
    change
      squarePotential η φ
            (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
            (facePerm_component B c d hd)
            (squareBoundary B d i t) -
          squarePotential η φ
            (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
            (facePerm_component B c d hd)
            (squareBoundary B d i (segmentZero B d i)) =
        squarePartialIntegral η d hd i t at hsquare
    rw [squarePartialIntegral_eq_cap
      η f d hd i hi hpos t] at hsquare
    linear_combination hcap - hsquare + hstart
  · have hzero : segmentLength B d i = 0 :=
      le_antisymm (le_of_not_gt hpos)
        (segmentLength_nonneg B d i)
    have ht : t = segmentZero B d i := by
      apply Subtype.ext
      have ht0 := t.property.1
      have ht1 := t.property.2
      simp only [segmentZero, Subtype.mk.injEq]
      linarith
    subst t
    exact hstart

/-- Agreement at the end of one square segment propagates to the start
of the next segment. -/
theorem capPotential_eq_squarePotential_next_start
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 5) (hi : i ≠ 0)
    (hwrap : ¬successorEnd B d ≤ incomingStart B d)
    (hend :
      capPotential η φ f d hd
          (capBaseSegment B f d i.castSucc
            (segmentEnd B d i.castSucc)) =
        squarePotential η φ
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (facePerm_component B c d hd)
          (squareBoundary B d i.castSucc
            (segmentEnd B d i.castSucc))) :
    capPotential η φ f d hd
        (capBaseSegment B f d i.succ
          (segmentZero B d i.succ)) =
      squarePotential η φ
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)
        (squareBoundary B d i.succ
          (segmentZero B d i.succ)) := by
  rw [← capBaseSegment_end_eq_next_zero B f d i,
    ← squareBoundary_end_eq_next_zero B d i hi hwrap]
  exact hend

/-- Cap and square potentials agree pointwise on every marked
square--cap seam. -/
theorem capPotential_eq_squarePotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) (hi : i ≠ 0)
    (hpos : 0 < segmentLength B d i)
    (t : SegmentParam B d i) :
    capPotential η φ f d hd
        (capBaseSegment B f d i t) =
      squarePotential η φ
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)
        (squareBoundary B d i t) := by
  have h1 :=
    capPotential_eq_squarePotential_segmentOne_start
      η φ hedge f d hd
  have h1all :
      ∀ t : SegmentParam B d 1,
        capPotential η φ f d hd
            (capBaseSegment B f d 1 t) =
          squarePotential η φ
            (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
            (facePerm_component B c d hd)
            (squareBoundary B d 1 t) :=
    capPotential_eq_squarePotential_of_start
      η φ f d hd 1 (by decide) h1
  by_cases hwrap :
      ¬successorEnd B d ≤ incomingStart B d
  · have h2 :=
      capPotential_eq_squarePotential_next_start
        η φ f d hd (1 : Fin 5) (by decide) hwrap
        (h1all (segmentEnd B d 1))
    have h2all :
        ∀ t : SegmentParam B d 2,
          capPotential η φ f d hd
              (capBaseSegment B f d 2 t) =
            squarePotential η φ
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (facePerm_component B c d hd)
              (squareBoundary B d 2 t) :=
      capPotential_eq_squarePotential_of_start
        η φ f d hd 2 (by decide) h2
    have h3 :=
      capPotential_eq_squarePotential_next_start
        η φ f d hd (2 : Fin 5) (by decide) hwrap
        (h2all (segmentEnd B d 2))
    have h3all :
        ∀ t : SegmentParam B d 3,
          capPotential η φ f d hd
              (capBaseSegment B f d 3 t) =
            squarePotential η φ
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (facePerm_component B c d hd)
              (squareBoundary B d 3 t) :=
      capPotential_eq_squarePotential_of_start
        η φ f d hd 3 (by decide) h3
    have h4 :=
      capPotential_eq_squarePotential_next_start
        η φ f d hd (3 : Fin 5) (by decide) hwrap
        (h3all (segmentEnd B d 3))
    have h4all :
        ∀ t : SegmentParam B d 4,
          capPotential η φ f d hd
              (capBaseSegment B f d 4 t) =
            squarePotential η φ
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (facePerm_component B c d hd)
              (squareBoundary B d 4 t) :=
      capPotential_eq_squarePotential_of_start
        η φ f d hd 4 (by decide) h4
    have h5 :=
      capPotential_eq_squarePotential_next_start
        η φ f d hd (4 : Fin 5) (by decide) hwrap
        (h4all (segmentEnd B d 4))
    have h5all :
        ∀ t : SegmentParam B d 5,
          capPotential η φ f d hd
              (capBaseSegment B f d 5 t) =
            squarePotential η φ
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (facePerm_component B c d hd)
              (squareBoundary B d 5 t) :=
      capPotential_eq_squarePotential_of_start
        η φ f d hd 5 (by decide) h5
    fin_cases i
    · contradiction
    · exact h1all t
    · exact h2all t
    · exact h3all t
    · exact h4all t
    · exact h5all t
  · have hdirect :
        successorEnd B d ≤ incomingStart B d :=
      Classical.byContradiction (fun h => hwrap h)
    fin_cases i
    · contradiction
    · exact h1all t
    all_goals
      simp [segmentLength, hdirect] at hpos

/-! ## Radial cap-seam compatibility -/

/-- At the beginning of a long face side, the band potential is the
vertex value plus the square endpoint potential used in the face-period
calculation. -/
theorem bandPotential_long_start
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    bandPotential η φ d.1
        (dartSource_component B c d hd)
        (bandLongBoundary B d (segmentZero B d 0)) =
      φ (G.dartVertex d) + dartPotential η d hd := by
  have h :=
    squarePotential_eq_bandPotential η φ hedge d hd
      (attachmentEnd B d)
  rw [← bandLongBoundary_zero B d] at h
  unfold squarePotential at h
  change
    φ (G.dartVertex d) + dartPotential η d hd =
      bandPotential η φ d.1
        (dartSource_component B c d hd)
        (bandLongBoundary B d (segmentZero B d 0)) at h
  exact h.symm

/-- The oriented edge integral attached to a dart is exactly the
difference of the endpoint vertex potentials. -/
theorem orientedEdgeIntegral_eq_vertexPotential_sub
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    orientedEdgeIntegral η d hd =
      φ (G.dartVertex (FaceCycles.facePerm B.rotationSystem d)) -
        φ (G.dartVertex d) := by
  rw [RibbonCellComplex.dartVertex_facePerm]
  rcases d with ⟨e, b⟩
  cases b
  · simp only [orientedEdgeIntegral, dartSign,
      Bool.false_eq_true, if_pos, Int.cast_one, one_mul,
      Multigraph.dartVertex,
      otherDartVertex_false]
    rw [← totalEdgePath_integral_of_mem η e hd]
    exact hedge e
  · have he :
        B.rotationSystem.componentOf (G.source e) = c :=
      (B.rotationSystem.component_sound e).trans hd
    simp only [orientedEdgeIntegral, dartSign,
      Bool.true_eq_false, if_false, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul,
      Multigraph.dartVertex,
      otherDartVertex_true]
    rw [← totalEdgePath_integral_of_mem η e he]
    rw [hedge e]
    ring

/-- The cap potential at the right base vertex of one triangle equals the
potential at the left base vertex of its successor. -/
theorem capPotential_right_eq_successor_left
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    capPotential η φ f d hd (rightPoint B f d) =
      capPotential η φ f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd)
        (leftPoint B f
          (CapCombinatorics.successor B.rotationSystem f d)) := by
  let d' :=
    CapCombinatorics.successor B.rotationSystem f d
  let hd' := successor_component B c f d hd
  have hdiff :=
    capPotential_sub η φ f d hd
      (leftPoint B f d) (rightPoint B f d)
  change
    capPotential η φ f d hd (rightPoint B f d) -
        capPotential η φ f d hd (leftPoint B f d) =
      baseIntegral η f d hd at hdiff
  have hsegments :=
    sum_baseSegmentIntegral_eq_baseIntegral η f d hd
  have hsegments' :
      (∑ i : Fin 6, ribbonSegmentIntegral η d hd i) =
        baseIntegral η f d hd := by
    calc
      (∑ i : Fin 6, ribbonSegmentIntegral η d hd i) =
          ∑ i : Fin 6, baseSegmentIntegral η f d hd i := by
            apply Finset.sum_congr rfl
            intro i _
            exact ribbonSegmentIntegral_eq_cap η f d hd i
      _ = baseIntegral η f d hd := hsegments
  have hstep :=
    sum_ribbonSegmentIntegral_eq_orientedEdge_add_potential
      η d hd
  have horient :=
    orientedEdgeIntegral_eq_vertexPotential_sub
      η φ hedge d hd
  have hanchor :=
    bandPotential_long_start η φ hedge d hd
  have hanchor' :=
    bandPotential_long_start η φ hedge (d' : G.Dart) hd'
  have hleft :
      capPotential η φ f d hd (leftPoint B f d) =
        bandPotential η φ (d : G.Dart).1
          (dartSource_component B c d hd)
          (bandLongBoundary B d (segmentZero B d 0)) := by
    unfold capPotential
    rw [cellIntegral_self, add_zero]
  have hleft' :
      capPotential η φ f d' hd'
          (leftPoint B f d') =
        bandPotential η φ (d' : G.Dart).1
          (dartSource_component B c d' hd')
          (bandLongBoundary B d'
            (segmentZero B d' 0)) := by
    unfold capPotential
    rw [cellIntegral_self, add_zero]
  change
    capPotential η φ f d hd (rightPoint B f d) =
      capPotential η φ f d' hd' (leftPoint B f d')
  change
    (∑ i : Fin 6, ribbonSegmentIntegral η d hd i) =
      orientedEdgeIntegral η d hd - dartPotential η d hd +
        dartPotential η
          (FaceCycles.facePerm B.rotationSystem d)
          (facePerm_component B c d hd) at hstep
  have hd'eq :
      (d' : G.Dart) =
        FaceCycles.facePerm B.rotationSystem d := rfl
  have hstep' :
      (∑ i : Fin 6, ribbonSegmentIntegral η d hd i) =
        orientedEdgeIntegral η d hd - dartPotential η d hd +
          dartPotential η (d' : G.Dart) hd' := by
    simpa only [hd'eq] using hstep
  have horient' :
      orientedEdgeIntegral η d hd =
        φ (G.dartVertex (d' : G.Dart)) -
          φ (G.dartVertex d) := by
    simpa only [hd'eq] using horient
  calc
    capPotential η φ f d hd (rightPoint B f d) =
        capPotential η φ f d hd (leftPoint B f d) +
          baseIntegral η f d hd := by
            linear_combination hdiff
    _ =
        bandPotential η φ (d : G.Dart).1
              (dartSource_component B c d hd)
              (bandLongBoundary B d (segmentZero B d 0)) +
          baseIntegral η f d hd := by rw [hleft]
    _ =
        bandPotential η φ (d : G.Dart).1
              (dartSource_component B c d hd)
              (bandLongBoundary B d (segmentZero B d 0)) +
          (∑ i : Fin 6,
            ribbonSegmentIntegral η d hd i) := by
              rw [hsegments']
    _ =
        bandPotential η φ (d : G.Dart).1
              (dartSource_component B c d hd)
              (bandLongBoundary B d (segmentZero B d 0)) +
          (orientedEdgeIntegral η d hd -
            dartPotential η d hd +
              dartPotential η (d' : G.Dart) hd') := by
                rw [hstep']
    _ =
        (φ (G.dartVertex d) + dartPotential η d hd) +
          (orientedEdgeIntegral η d hd -
            dartPotential η d hd +
              dartPotential η (d' : G.Dart) hd') := by
                rw [hanchor]
    _ =
        (φ (G.dartVertex d) + dartPotential η d hd) +
          ((φ (G.dartVertex (d' : G.Dart)) -
              φ (G.dartVertex d)) -
            dartPotential η d hd +
              dartPotential η (d' : G.Dart) hd') := by
                rw [horient']
    _ =
        φ (G.dartVertex (d' : G.Dart)) +
          dartPotential η (d' : G.Dart) hd' := by ring
    _ =
        bandPotential η φ (d' : G.Dart).1
          (dartSource_component B c d' hd')
          (bandLongBoundary B d'
            (segmentZero B d' 0)) := hanchor'.symm
    _ =
        capPotential η φ f d' hd'
          (leftPoint B f d') := hleft'.symm

/-- Integral from an arbitrary point of a radial leg to its base endpoint. -/
noncomputable def rightLegTailIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)) : ℂ :=
  cellIntegral η (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (CapMetricGluing.faceRightLeg B f d t)
    (rightPoint B f d)

/-- The corresponding tail integral on a left radial leg. -/
noncomputable def leftLegTailIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)) : ℂ :=
  cellIntegral η (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (CapMetricGluing.faceLeftLeg B f d t)
    (leftPoint B f d)

/-- The two literal occurrences of a radial seam have equal tail
integrals from every parameter value. -/
theorem rightLegTailIntegral_eq_successor_left
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)) :
    rightLegTailIntegral η f d hd t =
      leftLegTailIntegral η f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd) t := by
  let a :=
    convexPath
      (convex_Icc (0 : ℝ)
        (RibbonBoundaryGeometry.capRadius B f))
      t (legEnd B f)
  let pr :=
    a.map
      (CapMetricGluing.faceRightLeg_isometry B f d).continuous
  let d' :=
    CapCombinatorics.successor B.rotationSystem f d
  let hd' := successor_component B c f d hd
  let pl :=
    a.map
      (CapMetricGluing.faceLeftLeg_isometry B f d').continuous
  have hr :=
    pathPrimValue_eq_cellIntegral η
      (convex_faceTriangle B f d)
      (componentCapPoint B c f d hd)
      (continuous_componentCapMap B c f d hd) pr
  have hl :=
    pathPrimValue_eq_cellIntegral η
      (convex_faceTriangle B f d')
      (componentCapPoint B c f d' hd')
      (continuous_componentCapMap B c f d' hd') pl
  change
    pathPrimValue η
        (pr.map
          (continuous_componentCapMap B c f d hd)).extend
        (pr.map
          (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn =
      rightLegTailIntegral η f d hd t at hr
  change
    pathPrimValue η
        (pl.map
          (continuous_componentCapMap B c f d' hd')).extend
        (pl.map
          (continuous_componentCapMap B c f d' hd')).continuous_extend.continuousOn =
      leftLegTailIntegral η f d' hd' t at hl
  have heq :
      pathPrimValue η
          (pr.map
            (continuous_componentCapMap B c f d hd)).extend
          (pr.map
            (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn =
        pathPrimValue η
          (pl.map
            (continuous_componentCapMap B c f d' hd')).extend
          (pl.map
            (continuous_componentCapMap B c f d' hd')).continuous_extend.continuousOn := by
    apply pathPrimValue_congr_Icc
    intro r hrI
    rw [Path.extend_apply _ hrI, Path.extend_apply _ hrI]
    apply Subtype.ext
    exact cap_seam_eq B f d (a ⟨r, hrI⟩)
  exact hr.symm.trans (heq.trans hl)

/-- Cap potentials agree pointwise on every radial cap seam. -/
theorem capPotential_eq_successor
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)) :
    capPotential η φ f d hd
        (CapMetricGluing.faceRightLeg B f d t) =
      capPotential η φ f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd)
        (CapMetricGluing.faceLeftLeg B f
          (CapCombinatorics.successor B.rotationSystem f d) t) := by
  let d' :=
    CapCombinatorics.successor B.rotationSystem f d
  let hd' := successor_component B c f d hd
  have hr :=
    capPotential_sub η φ f d hd
      (CapMetricGluing.faceRightLeg B f d t)
      (rightPoint B f d)
  have hl :=
    capPotential_sub η φ f d' hd'
      (CapMetricGluing.faceLeftLeg B f d' t)
      (leftPoint B f d')
  change
    capPotential η φ f d hd (rightPoint B f d) -
        capPotential η φ f d hd
          (CapMetricGluing.faceRightLeg B f d t) =
      rightLegTailIntegral η f d hd t at hr
  change
    capPotential η φ f d' hd' (leftPoint B f d') -
        capPotential η φ f d' hd'
          (CapMetricGluing.faceLeftLeg B f d' t) =
      leftLegTailIntegral η f d' hd' t at hl
  have hbase :=
    capPotential_right_eq_successor_left
      η φ hedge f d hd
  have htail :=
    rightLegTailIntegral_eq_successor_left
      η f d hd t
  change
    capPotential η φ f d hd
        (CapMetricGluing.faceRightLeg B f d t) =
      capPotential η φ f d' hd'
        (CapMetricGluing.faceLeftLeg B f d' t)
  calc
    capPotential η φ f d hd
          (CapMetricGluing.faceRightLeg B f d t) =
        capPotential η φ f d hd (rightPoint B f d) -
          rightLegTailIntegral η f d hd t := by
            linear_combination -hr
    _ =
        capPotential η φ f d' hd' (leftPoint B f d') -
          leftLegTailIntegral η f d' hd' t := by
            rw [hbase, htail]
    _ =
        capPotential η φ f d' hd'
          (CapMetricGluing.faceLeftLeg B f d' t) := by
            linear_combination hl

/-! ## Descent through the polygonal quotient -/

/-- Cellwise potential on the complete raw coproduct.  Cells outside the
selected component are assigned zero; no gluing crosses components. -/
noncomputable def rawPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ) :
    RawCell B → ℂ
  | Sum.inl ⟨v, p⟩ =>
      if hv : B.rotationSystem.componentOf v = c then
        squarePotential η φ v hv p
      else 0
  | Sum.inr (Sum.inl ⟨e, p⟩) =>
      if he :
          B.rotationSystem.componentOf (G.source e) = c then
        bandPotential η φ e he p
      else 0
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, p⟩)) =>
      if hd :
          B.rotationSystem.componentOf (G.dartVertex d) = c then
        capPotential η φ f d hd p
      else 0
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

@[simp] theorem rawPotential_square_of_component
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p : RibbonBandGluing.UnitSquareCell) :
    rawPotential η φ (rawSquare B v p) =
      squarePotential η φ v hv p := by
  simp [rawPotential, rawSquare, hv]

@[simp] theorem rawPotential_band_of_component
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p : RibbonBandGluing.BandRectangleCell B e) :
    rawPotential η φ (rawBand B e p) =
      bandPotential η φ e he p := by
  simp [rawPotential, rawBand, he]

@[simp] theorem rawPotential_cap_of_component
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (p : CapMetricGluing.FaceTriangle B f d) :
    rawPotential η φ (rawCapTriangle B f d p) =
      capPotential η φ f d hd p := by
  simp [rawPotential, rawCapTriangle, hd]

/-- The cellwise potential respects every generating gluing, provided the
chosen component is not an isolated-vertex component. -/
theorem rawPotential_eq_of_elementary
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    rawPotential η φ x = rawPotential η φ y := by
  cases h with
  | square_band d t =>
      by_cases hd :
          B.rotationSystem.componentOf (G.dartVertex d) = c
      · have he :
            B.rotationSystem.componentOf (G.source d.1) = c :=
          dartSource_component B c d hd
        simp only [rawSquare, rawBand, rawPotential,
          dif_pos hd, dif_pos he]
        exact squarePotential_eq_bandPotential
          η φ hedge d hd t
      · have he :
            B.rotationSystem.componentOf (G.source d.1) ≠ c := by
          intro he
          exact hd
            ((componentOf_dartVertex_eq_source
              B.rotationSystem d).trans he)
        simp [rawSquare, rawBand, rawPotential, hd, he]
  | band_cap f d t =>
      by_cases hd :
          B.rotationSystem.componentOf (G.dartVertex d) = c
      · have he :
            B.rotationSystem.componentOf (G.source (d : G.Dart).1) = c :=
          dartSource_component B c d hd
        simp only [rawBand, rawCapTriangle, rawPotential,
          dif_pos hd, dif_pos he]
        exact
          (capPotential_eq_bandPotential
            η φ f d hd t).symm
      · have he :
            B.rotationSystem.componentOf (G.source (d : G.Dart).1) ≠ c := by
          intro he
          exact hd
            ((componentOf_dartVertex_eq_source
              B.rotationSystem d).trans he)
        simp [rawBand, rawCapTriangle, rawPotential, hd, he]
  | square_cap f d i hi hpos t =>
      by_cases hd :
          B.rotationSystem.componentOf (G.dartVertex d) = c
      · have hv :
            B.rotationSystem.componentOf
                (G.dartVertex
                  (FaceCycles.facePerm B.rotationSystem d)) = c :=
          facePerm_component B c d hd
        simp only [rawSquare, rawCapTriangle, rawPotential,
          dif_pos hd, dif_pos hv]
        exact
          (capPotential_eq_squarePotential
            η φ hedge f d hd i hi hpos t).symm
      · have hv :
            B.rotationSystem.componentOf
                (G.dartVertex
                  (FaceCycles.facePerm B.rotationSystem d)) ≠ c := by
          intro hv
          exact hd
            ((componentOf_facePerm B.rotationSystem d).symm.trans hv)
        change
          B.rotationSystem.componentOf
              (G.dartVertex
                (B.rotationSystem.rotation.symm
                  (G.reverseDart d))) ≠ c at hv
        simp [rawSquare, rawCapTriangle, rawPotential, hd, hv]
  | cap_seam f d t =>
      by_cases hd :
          B.rotationSystem.componentOf (G.dartVertex d) = c
      · have hd' :=
          successor_component B c f d hd
        simp only [rawCapTriangle, rawPotential,
          dif_pos hd, dif_pos hd']
        exact capPotential_eq_successor
          η φ hedge f d hd t
      · have hd' :
            B.rotationSystem.componentOf
                (G.dartVertex
                  (CapCombinatorics.successor
                    B.rotationSystem f d : G.Dart)) ≠ c := by
          intro hd'
          exact hd
            ((componentOf_facePerm B.rotationSystem d).symm.trans hd')
        simp [rawCapTriangle, rawPotential, hd, hd']
  | isolated_cap v i t =>
      have hv := hnonisolated v
      simp [rawSquare, rawIsolatedCap, rawPotential, hv]

/-- The same equality holds for the equivalence closure of the generating
gluing relation. -/
theorem rawPotential_eq_of_eqvGen
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    {x y : RawCell B}
    (h : Relation.EqvGen (ElementaryGlue B) x y) :
    rawPotential η φ x = rawPotential η φ y := by
  induction h with
  | rel x y hxy =>
      exact rawPotential_eq_of_elementary
        η φ hedge hnonisolated hxy
  | refl => rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz =>
      exact ihxy.trans ihyz

/-- The descended primitive candidate on the complete polygonal quotient. -/
noncomputable def quotientPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c) :
    PolygonalSurface B → ℂ :=
  Quotient.lift (rawPotential η φ)
    (fun _ _ h =>
      rawPotential_eq_of_eqvGen
        η φ hedge hnonisolated h)

@[simp] theorem quotientPotential_quotientMap
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    (x : RawCell B) :
    quotientPotential η φ hedge hnonisolated
        (quotientMap B x) =
      rawPotential η φ x :=
  rfl

/-- Restriction of the descended potential to the selected component. -/
noncomputable def componentPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c) :
    ComponentSurface B c → ℂ :=
  fun z => quotientPotential η φ hedge hnonisolated z.1

end PolygonalCellularPrimitivePotential
end SdpBounds
