import SdpBounds.Proofs.PolygonalRibbonBoundaryPeriod
import SdpBounds.Proofs.PolygonalCellularVertexPaths
import SdpBounds.Proofs.RibbonCellularGenus

/-!
# Cellular face periods of the polygonal surface

The literal boundary of a face is compared with the chosen cellular edge
paths.  The comparison is made inside the actual square and band cells:
changing the transverse point at which an edge is crossed only adds
endpoint differences in the two incident vertex squares.  Those endpoint
differences telescope around a face.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval BigOperators

namespace SdpBounds
namespace PolygonalCellularFacePeriod

open Jacobians
open CellIntegralAlgebra
open Multigraph
open PathPrimitiveAlgebra
open PolygonalCapBoundaryPeriod
open PolygonalCellPaths
open PolygonalCellularEdgePaths
open PolygonalCellularVertexPaths
open PolygonalRibbonBoundaryPeriod
open PolygonalSurfaceComponents
open PolygonalSurfaceQuotient
open RibbonBoundaryGeometry
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

section Period

variable
    {B : RibbonBlueprint G}
    {c : B.rotationSystem.Component}
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]

/-- Endpoint-difference integral inside an arbitrary component square. -/
noncomputable def squareCellIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p q : RibbonBandGluing.UnitSquareCell) : ℂ :=
  cellIntegral η convex_unitSquare
    (componentSquarePoint B c v hv)
    (continuous_componentSquareMap B c v hv) p q

/-- Endpoint-difference integral inside an arbitrary component band. -/
noncomputable def bandCellIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p q : RibbonBandGluing.BandRectangleCell B e) : ℂ :=
  cellIntegral η (convex_bandRectangle B e)
    (componentBandPoint B c e he)
    (continuous_componentBandMap B c e he) p q

theorem componentSquarePath_integral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p q : RibbonBandGluing.UnitSquareCell) :
    pathPrimValue η
        (componentSquarePath B c v hv p q).extend
        (componentSquarePath B c v hv p q).continuous_extend.continuousOn =
      squareCellIntegral η v hv p q := by
  exact pathPrimValue_eq_cellIntegral η convex_unitSquare
    (componentSquarePoint B c v hv)
    (continuous_componentSquareMap B c v hv)
    (convexPath convex_unitSquare p q)

theorem componentBandPath_integral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p q : RibbonBandGluing.BandRectangleCell B e) :
    pathPrimValue η
        (componentBandPath B c e he p q).extend
        (componentBandPath B c e he p q).continuous_extend.continuousOn =
      bandCellIntegral η e he p q := by
  exact pathPrimValue_eq_cellIntegral η
    (convex_bandRectangle B e)
    (componentBandPoint B c e he)
    (continuous_componentBandMap B c e he)
    (convexPath (convex_bandRectangle B e) p q)

/-- The chosen edge path is exactly the sum of its two square connectors
and its affine band connector. -/
theorem edgePath_integral_eq_three_cells
    (η : HolomorphicOneForms (ComponentSurface B c))
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    pathPrimValue η
        (PolygonalCellularEdgePaths.edgePath B c e he).extend
        (PolygonalCellularEdgePaths.edgePath B c e he).continuous_extend.continuousOn =
      squareCellIntegral η (G.source e) he
          PolygonalSurfaceComponents.squareCenter
          (RibbonBandGluing.squareAttach B (e, false)
            (attachmentMidpoint B (e, false))) +
        bandCellIntegral η e he
          (RibbonBandGluing.bandAttach B (e, false)
            (attachmentMidpoint B (e, false)))
          (RibbonBandGluing.bandAttach B (e, true)
            (attachmentMidpoint B (e, true))) +
      squareCellIntegral η (G.target e)
          ((B.rotationSystem.component_sound e).symm.trans he)
          (RibbonBandGluing.squareAttach B (e, true)
            (attachmentMidpoint B (e, true)))
          PolygonalSurfaceComponents.squareCenter := by
  let ps :=
    componentSquarePath B c (G.source e) he
      PolygonalSurfaceComponents.squareCenter
      (RibbonBandGluing.squareAttach B (e, false)
        (attachmentMidpoint B (e, false)))
  let pb :=
    componentBandPath B c e he
      (RibbonBandGluing.bandAttach B (e, false)
        (attachmentMidpoint B (e, false)))
      (RibbonBandGluing.bandAttach B (e, true)
        (attachmentMidpoint B (e, true)))
  let pt :=
    componentSquarePath B c (G.target e)
      ((B.rotationSystem.component_sound e).symm.trans he)
      (RibbonBandGluing.squareAttach B (e, true)
        (attachmentMidpoint B (e, true)))
      PolygonalSurfaceComponents.squareCenter
  let psc := ps.cast rfl (sourceMidpoint_eq_band B c e he).symm
  let ptc := pt.cast (targetMidpoint_eq_band B c e he).symm rfl
  change
    pathPrimValue η (psc.trans (pb.trans ptc)).extend
        (psc.trans (pb.trans ptc)).continuous_extend.continuousOn = _
  calc
    _ =
        pathPrimValue η psc.extend psc.continuous_extend.continuousOn +
          pathPrimValue η (pb.trans ptc).extend
            (pb.trans ptc).continuous_extend.continuousOn :=
      pathPrimValue_trans η psc (pb.trans ptc)
    _ =
        pathPrimValue η psc.extend psc.continuous_extend.continuousOn +
          (pathPrimValue η pb.extend pb.continuous_extend.continuousOn +
            pathPrimValue η ptc.extend
              ptc.continuous_extend.continuousOn) := by
      rw [pathPrimValue_trans]
    _ = _ := by
      rw [show
          pathPrimValue η psc.extend
              psc.continuous_extend.continuousOn =
            pathPrimValue η ps.extend
              ps.continuous_extend.continuousOn by
            exact pathPrimValue_cast η ps rfl
              (sourceMidpoint_eq_band B c e he).symm,
        show
          pathPrimValue η ptc.extend
              ptc.continuous_extend.continuousOn =
            pathPrimValue η pt.extend
              pt.continuous_extend.continuousOn by
            exact pathPrimValue_cast η pt
              (targetMidpoint_eq_band B c e he).symm rfl]
      dsimp only [ps, pb, pt]
      rw [componentSquarePath_integral,
        componentBandPath_integral, componentSquarePath_integral]
      ring

/-- A straight attachment interval has the same integral when viewed from
the square and from the band, because the two mapped paths are pointwise
equal in the literal quotient. -/
theorem squareAttachmentIntegral_eq_bandAttachmentIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (s t : RibbonBandGluing.AttachmentParam B d) :
    squareCellIntegral η (G.dartVertex d) hd
        (RibbonBandGluing.squareAttach B d s)
        (RibbonBandGluing.squareAttach B d t) =
      bandCellIntegral η d.1
        (dartSource_component B c d hd)
        (RibbonBandGluing.bandAttach B d s)
        (RibbonBandGluing.bandAttach B d t) := by
  let a :=
    convexPath
      (convex_Icc (0 : ℝ) (B.dartWidth d)) s t
  let ps :=
    a.map (RibbonBandGluing.isometry_squareAttach B d).continuous
  let pb :=
    a.map (RibbonBandGluing.isometry_bandAttach B d).continuous
  have hs :=
    pathPrimValue_eq_cellIntegral η convex_unitSquare
      (componentSquarePoint B c (G.dartVertex d) hd)
      (continuous_componentSquareMap B c (G.dartVertex d) hd) ps
  have hb :=
    pathPrimValue_eq_cellIntegral η
      (convex_bandRectangle B d.1)
      (componentBandPoint B c d.1
        (dartSource_component B c d hd))
      (continuous_componentBandMap B c d.1
        (dartSource_component B c d hd)) pb
  change
    pathPrimValue η
        (ps.map
          (continuous_componentSquareMap B c (G.dartVertex d) hd)).extend
        (ps.map
          (continuous_componentSquareMap B c
            (G.dartVertex d) hd)).continuous_extend.continuousOn =
      squareCellIntegral η (G.dartVertex d) hd
        (RibbonBandGluing.squareAttach B d s)
        (RibbonBandGluing.squareAttach B d t) at hs
  change
    pathPrimValue η
        (pb.map
          (continuous_componentBandMap B c d.1
            (dartSource_component B c d hd))).extend
        (pb.map
          (continuous_componentBandMap B c d.1
            (dartSource_component B c d hd))).continuous_extend.continuousOn =
      bandCellIntegral η d.1
        (dartSource_component B c d hd)
        (RibbonBandGluing.bandAttach B d s)
        (RibbonBandGluing.bandAttach B d t) at hb
  have heq :
      pathPrimValue η
          (ps.map
            (continuous_componentSquareMap B c
              (G.dartVertex d) hd)).extend
          (ps.map
            (continuous_componentSquareMap B c
              (G.dartVertex d) hd)).continuous_extend.continuousOn =
        pathPrimValue η
          (pb.map
            (continuous_componentBandMap B c d.1
              (dartSource_component B c d hd))).extend
          (pb.map
            (continuous_componentBandMap B c d.1
              (dartSource_component B c d hd))).continuous_extend.continuousOn := by
    apply pathPrimValue_congr_Icc
    intro r hr
    rw [Path.extend_apply _ hr, Path.extend_apply _ hr]
    apply Subtype.ext
    exact square_band_eq B d (a ⟨r, hr⟩)
  exact hs.symm.trans (heq.trans hb)

theorem bandLongBoundary_zero
    (B : RibbonBlueprint G) (d : G.Dart) :
    bandLongBoundary B d (segmentZero B d 0) =
      RibbonBandGluing.bandAttach B d (attachmentEnd B d) := by
  rcases d with ⟨e, b⟩
  cases b <;>
    apply Subtype.ext <;>
    simp [bandLongBoundary, bandLongBoundaryPoint,
      segmentZero, attachmentEnd, RibbonBandGluing.bandAttach,
      RibbonBandGluing.bandPoint, segmentLength,
      RibbonBlueprint.dartWidth]

theorem bandLongBoundary_end
    (B : RibbonBlueprint G) (d : G.Dart) :
    bandLongBoundary B d (segmentEnd B d 0) =
      RibbonBandGluing.bandAttach B (G.reverseDart d)
        (attachmentZero B (G.reverseDart d)) := by
  rcases d with ⟨e, b⟩
  cases b <;>
    apply Subtype.ext <;>
    simp [bandLongBoundary, bandLongBoundaryPoint,
      segmentEnd, attachmentZero, RibbonBandGluing.bandAttach,
      RibbonBandGluing.bandPoint, segmentLength,
      Multigraph.reverseDart, RibbonBlueprint.dartWidth]

/-- The band term furnished by the cap-boundary calculation is exactly the
endpoint-difference integral along the appropriate long side. -/
theorem bandSegmentIntegral_eq_bandCell
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    bandSegmentIntegral η d hd =
      bandCellIntegral η d.1
        (dartSource_component B c d hd)
        (RibbonBandGluing.bandAttach B d (attachmentEnd B d))
        (RibbonBandGluing.bandAttach B (G.reverseDart d)
          (attachmentZero B (G.reverseDart d))) := by
  unfold bandSegmentIntegral bandCellIntegral
  rw [bandLongBoundary_zero, bandLongBoundary_end]

/-- Integral from the square centre at a dart to the point where that
dart's long face side begins. -/
noncomputable def dartPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  squareCellIntegral η (G.dartVertex d) hd
    PolygonalSurfaceComponents.squareCenter
    (RibbonBandGluing.squareAttach B d (attachmentEnd B d))

/-- Integral from the terminal vertex centre of `d` to the point at which
the long band side arrives.  It is written in the square indexed by the
next face dart, which is the same terminal vertex. -/
noncomputable def incomingPotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  squareCellIntegral η
    (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
    (facePerm_component B c d hd)
    PolygonalSurfaceComponents.squareCenter
    (RibbonBandGluing.squareAttach B (G.reverseDart d)
      (attachmentZero B (G.reverseDart d)))

/-- Integral of the underlying chosen edge, with the orientation specified
by a dart. -/
noncomputable def orientedEdgeIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  (dartSign d : ℂ) *
    pathPrimValue η
      (PolygonalCellularEdgePaths.edgePath B c d.1
        (dartSource_component B c d hd)).extend
      (PolygonalCellularEdgePaths.edgePath B c d.1
        (dartSource_component B c d hd)).continuous_extend.continuousOn

/-- Crossing an edge on its face side differs from the oriented cellular
edge only by the two endpoint potentials. -/
theorem orientedEdgeIntegral_eq_potential_add_band
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    orientedEdgeIntegral η d hd =
      dartPotential η d hd + bandSegmentIntegral η d hd -
        incomingPotential η d hd := by
  rcases d with ⟨e, b⟩
  cases b
  · simp only [orientedEdgeIntegral, dartSign, Bool.false_eq_true,
      if_pos, Int.cast_one, one_mul]
    rw [edgePath_integral_eq_three_cells,
      bandSegmentIntegral_eq_bandCell]
    unfold dartPotential incomingPotential
    simp only [RibbonCellComplex.dartVertex_facePerm]
    have hs :=
      cellIntegral_add η convex_unitSquare
        (componentSquarePoint B c (G.source e) hd)
        (continuous_componentSquareMap B c (G.source e) hd)
        PolygonalSurfaceComponents.squareCenter
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentEnd B (e, false)))
    have hbs :=
      squareAttachmentIntegral_eq_bandAttachmentIntegral
        η (e, false) hd
        (attachmentMidpoint B (e, false))
        (attachmentEnd B (e, false))
    have hb₁ :=
      cellIntegral_add η (convex_bandRectangle B e)
        (componentBandPoint B c e
          (dartSource_component B c (e, false) hd))
        (continuous_componentBandMap B c e
          (dartSource_component B c (e, false) hd))
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentEnd B (e, false)))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentZero B (e, true)))
    have hb₂ :=
      cellIntegral_add η (convex_bandRectangle B e)
        (componentBandPoint B c e
          (dartSource_component B c (e, false) hd))
        (continuous_componentBandMap B c e
          (dartSource_component B c (e, false) hd))
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentZero B (e, true)))
    have hbt :=
      squareAttachmentIntegral_eq_bandAttachmentIntegral
        η (e, true)
        ((B.rotationSystem.component_sound e).symm.trans hd)
        (attachmentMidpoint B (e, true))
        (attachmentZero B (e, true))
    have ht :=
      cellIntegral_add η convex_unitSquare
        (componentSquarePoint B c (G.target e)
          ((B.rotationSystem.component_sound e).symm.trans hd))
        (continuous_componentSquareMap B c (G.target e)
          ((B.rotationSystem.component_sound e).symm.trans hd))
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentZero B (e, true)))
        PolygonalSurfaceComponents.squareCenter
    have hsym :=
      cellIntegral_symm η convex_unitSquare
        (componentSquarePoint B c (G.target e)
          ((B.rotationSystem.component_sound e).symm.trans hd))
        (continuous_componentSquareMap B c (G.target e)
          ((B.rotationSystem.component_sound e).symm.trans hd))
        PolygonalSurfaceComponents.squareCenter
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentZero B (e, true)))
    change
      squareCellIntegral η (G.source e) hd
          PolygonalSurfaceComponents.squareCenter
          (RibbonBandGluing.squareAttach B (e, false)
            (attachmentMidpoint B (e, false))) +
          bandCellIntegral η e
            (dartSource_component B c (e, false) hd)
            (RibbonBandGluing.bandAttach B (e, false)
              (attachmentMidpoint B (e, false)))
            (RibbonBandGluing.bandAttach B (e, true)
              (attachmentMidpoint B (e, true))) +
          squareCellIntegral η (G.target e)
            ((B.rotationSystem.component_sound e).symm.trans hd)
            (RibbonBandGluing.squareAttach B (e, true)
              (attachmentMidpoint B (e, true)))
            PolygonalSurfaceComponents.squareCenter =
        squareCellIntegral η (G.source e) hd
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, false)
              (attachmentEnd B (e, false))) +
          bandCellIntegral η e
            (dartSource_component B c (e, false) hd)
            (RibbonBandGluing.bandAttach B (e, false)
              (attachmentEnd B (e, false)))
            (RibbonBandGluing.bandAttach B (e, true)
              (attachmentZero B (e, true))) -
          squareCellIntegral η (G.target e)
            ((B.rotationSystem.component_sound e).symm.trans hd)
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, true)
              (attachmentZero B (e, true)))
    simp only [Multigraph.dartVertex,
      Prod.fst, Prod.snd] at *
    have hrev : G.reverseDart (e, false) = (e, true) := rfl
    simp only [hrev] at *
    unfold squareCellIntegral bandCellIntegral at *
    linear_combination
      hs + hb₂ - hb₁ - ht + hbt + hsym - hbs
  · simp only [orientedEdgeIntegral, dartSign, Bool.true_eq_false,
      if_false, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [edgePath_integral_eq_three_cells,
      bandSegmentIntegral_eq_bandCell]
    unfold dartPotential incomingPotential
    simp only [RibbonCellComplex.dartVertex_facePerm]
    have ht :=
      cellIntegral_add η convex_unitSquare
        (componentSquarePoint B c (G.target e) hd)
        (continuous_componentSquareMap B c (G.target e) hd)
        PolygonalSurfaceComponents.squareCenter
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentEnd B (e, true)))
    have hbt :=
      squareAttachmentIntegral_eq_bandAttachmentIntegral
        η (e, true) hd
        (attachmentMidpoint B (e, true))
        (attachmentEnd B (e, true))
    have hb₁ :=
      cellIntegral_add η (convex_bandRectangle B e)
        (componentBandPoint B c e
          (dartSource_component B c (e, true) hd))
        (continuous_componentBandMap B c e
          (dartSource_component B c (e, true) hd))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentEnd B (e, true)))
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentZero B (e, false)))
    have hb₂ :=
      cellIntegral_add η (convex_bandRectangle B e)
        (componentBandPoint B c e
          (dartSource_component B c (e, true) hd))
        (continuous_componentBandMap B c e
          (dartSource_component B c (e, true) hd))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentMidpoint B (e, true)))
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentZero B (e, false)))
    have hbs :=
      squareAttachmentIntegral_eq_bandAttachmentIntegral
        η (e, false)
        ((B.rotationSystem.component_sound e).trans hd)
        (attachmentMidpoint B (e, false))
        (attachmentZero B (e, false))
    have hs :=
      cellIntegral_add η convex_unitSquare
        (componentSquarePoint B c (G.source e)
          ((B.rotationSystem.component_sound e).trans hd))
        (continuous_componentSquareMap B c (G.source e)
          ((B.rotationSystem.component_sound e).trans hd))
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentZero B (e, false)))
        PolygonalSurfaceComponents.squareCenter
    have hsymt :=
      cellIntegral_symm η convex_unitSquare
        (componentSquarePoint B c (G.target e) hd)
        (continuous_componentSquareMap B c (G.target e) hd)
        PolygonalSurfaceComponents.squareCenter
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentMidpoint B (e, true)))
    have hsymb :=
      cellIntegral_symm η (convex_bandRectangle B e)
        (componentBandPoint B c e
          (dartSource_component B c (e, true) hd))
        (continuous_componentBandMap B c e
          (dartSource_component B c (e, true) hd))
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentMidpoint B (e, true)))
    have hsyms :=
      cellIntegral_symm η convex_unitSquare
        (componentSquarePoint B c (G.source e)
          ((B.rotationSystem.component_sound e).trans hd))
        (continuous_componentSquareMap B c (G.source e)
          ((B.rotationSystem.component_sound e).trans hd))
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentMidpoint B (e, false)))
        PolygonalSurfaceComponents.squareCenter
    have hsymend :=
      cellIntegral_symm η convex_unitSquare
        (componentSquarePoint B c (G.source e)
          ((B.rotationSystem.component_sound e).trans hd))
        (continuous_componentSquareMap B c (G.source e)
          ((B.rotationSystem.component_sound e).trans hd))
        PolygonalSurfaceComponents.squareCenter
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentZero B (e, false)))
    change
      -(squareCellIntegral η (G.source e)
            ((B.rotationSystem.component_sound e).trans hd)
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, false)
              (attachmentMidpoint B (e, false))) +
          bandCellIntegral η e
            ((B.rotationSystem.component_sound e).trans hd)
            (RibbonBandGluing.bandAttach B (e, false)
              (attachmentMidpoint B (e, false)))
            (RibbonBandGluing.bandAttach B (e, true)
              (attachmentMidpoint B (e, true))) +
          squareCellIntegral η (G.target e) hd
            (RibbonBandGluing.squareAttach B (e, true)
              (attachmentMidpoint B (e, true)))
            PolygonalSurfaceComponents.squareCenter) =
        squareCellIntegral η (G.target e) hd
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, true)
              (attachmentEnd B (e, true))) +
          bandCellIntegral η e
            ((B.rotationSystem.component_sound e).trans hd)
            (RibbonBandGluing.bandAttach B (e, true)
              (attachmentEnd B (e, true)))
            (RibbonBandGluing.bandAttach B (e, false)
              (attachmentZero B (e, false))) -
          squareCellIntegral η (G.source e)
            ((B.rotationSystem.component_sound e).trans hd)
            PolygonalSurfaceComponents.squareCenter
            (RibbonBandGluing.squareAttach B (e, false)
              (attachmentZero B (e, false)))
    simp only [Multigraph.dartVertex,
      Prod.fst, Prod.snd] at *
    have hrev : G.reverseDart (e, true) = (e, false) := rfl
    simp only [hrev] at *
    unfold squareCellIntegral bandCellIntegral at *
    linear_combination
      ht - hsymt - hb₁ - hbt + hb₂ - hsymb +
      hbs - hsyms - hs + hsymend

/-- The complete square arc following a dart, expressed only by its two
attachment endpoints in the terminal vertex square. -/
noncomputable def squareArcIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  squareCellIntegral η
    (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
    (facePerm_component B c d hd)
    (RibbonBandGluing.squareAttach B (G.reverseDart d)
      (attachmentZero B (G.reverseDart d)))
    (RibbonBandGluing.squareAttach B
      (FaceCycles.facePerm B.rotationSystem d)
      (attachmentEnd B
        (FaceCycles.facePerm B.rotationSystem d)))

/-- Every auxiliary square segment, including a zero-length one, is its
canonical square endpoint difference. -/
theorem ribbonSegmentIntegral_eq_squareCell_of_ne_zero
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) (hi : i ≠ 0) :
    ribbonSegmentIntegral η d hd i =
      squareCellIntegral η
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)
        (squareBoundary B d i (segmentZero B d i))
        (squareBoundary B d i (segmentEnd B d i)) := by
  unfold ribbonSegmentIntegral
  split_ifs with hi0 hpos
  · exact False.elim (hi hi0)
  · rfl
  · have hzero : segmentLength B d i = 0 :=
      le_antisymm (le_of_not_gt hpos) (segmentLength_nonneg B d i)
    have hp :
        squareBoundary B d i (segmentZero B d i) =
          squareBoundary B d i (segmentEnd B d i) := by
      congr 2
      apply Subtype.ext
      simpa [segmentZero, segmentEnd] using hzero.symm
    rw [hp]
    exact (cellIntegral_self η convex_unitSquare
      (componentSquarePoint B c
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd))
      (continuous_componentSquareMap B c
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (facePerm_component B c d hd)) _).symm

theorem squareBoundary_one_zero
    (B : RibbonBlueprint G) (d : G.Dart) :
    squareBoundary B d 1 (segmentZero B d 1) =
      RibbonBandGluing.squareAttach B (G.reverseDart d)
        (attachmentZero B (G.reverseDart d)) := by
  rcases d with ⟨e, b⟩
  cases b <;>
    apply Subtype.ext <;>
    simp [squareBoundary, squareBoundaryPoint, segmentZero,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
      attachmentZero, incomingStart, Multigraph.reverseDart]

theorem squareBoundary_one_end_of_direct
    (B : RibbonBlueprint G) (d : G.Dart)
    (h : successorEnd B d ≤ incomingStart B d) :
    squareBoundary B d 1 (segmentEnd B d 1) =
      RibbonBandGluing.squareAttach B
        (FaceCycles.facePerm B.rotationSystem d)
        (attachmentEnd B
          (FaceCycles.facePerm B.rotationSystem d)) := by
  apply Subtype.ext
  apply Prod.ext
  · change
      incomingStart B d - segmentLength B d 1 =
        successorEnd B d
    simp [segmentLength, h]
  · simp [squareBoundary, squareBoundaryPoint, segmentEnd,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint]

theorem squareBoundary_five_end_of_wrap
    (B : RibbonBlueprint G) (d : G.Dart)
    (h : ¬successorEnd B d ≤ incomingStart B d) :
    squareBoundary B d 5 (segmentEnd B d 5) =
      RibbonBandGluing.squareAttach B
        (FaceCycles.facePerm B.rotationSystem d)
        (attachmentEnd B
          (FaceCycles.facePerm B.rotationSystem d)) := by
  apply Subtype.ext
  apply Prod.ext
  · change
      1 - segmentLength B d 5 = successorEnd B d
    simp [segmentLength, h]
  · simp [squareBoundary, squareBoundaryPoint, segmentEnd,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint]

theorem squareBoundary_one_end_eq_two_zero_of_wrap
    (B : RibbonBlueprint G) (d : G.Dart)
    (h : ¬successorEnd B d ≤ incomingStart B d) :
    squareBoundary B d 1 (segmentEnd B d 1) =
      squareBoundary B d 2 (segmentZero B d 2) := by
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareBoundary, squareBoundaryPoint, segmentEnd, segmentZero,
      segmentLength, h]

theorem squareBoundary_two_end_eq_three_zero
    (B : RibbonBlueprint G) (d : G.Dart)
    (h : ¬successorEnd B d ≤ incomingStart B d) :
    squareBoundary B d 2 (segmentEnd B d 2) =
      squareBoundary B d 3 (segmentZero B d 3) := by
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareBoundary, squareBoundaryPoint, segmentEnd, segmentZero,
      segmentLength, h]

theorem squareBoundary_three_end_eq_four_zero
    (B : RibbonBlueprint G) (d : G.Dart)
    (h : ¬successorEnd B d ≤ incomingStart B d) :
    squareBoundary B d 3 (segmentEnd B d 3) =
      squareBoundary B d 4 (segmentZero B d 4) := by
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareBoundary, squareBoundaryPoint, segmentEnd, segmentZero,
      segmentLength, h]

theorem squareBoundary_four_end_eq_five_zero
    (B : RibbonBlueprint G) (d : G.Dart)
    (h : ¬successorEnd B d ≤ incomingStart B d) :
    squareBoundary B d 4 (segmentEnd B d 4) =
      squareBoundary B d 5 (segmentZero B d 5) := by
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareBoundary, squareBoundaryPoint, segmentEnd, segmentZero,
      segmentLength, h]

theorem squareBoundary_zero_eq_end_of_length_zero
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (hzero : segmentLength B d i = 0) :
    squareBoundary B d i (segmentZero B d i) =
      squareBoundary B d i (segmentEnd B d i) := by
  congr 2
  apply Subtype.ext
  simpa [segmentZero, segmentEnd] using hzero.symm

theorem ribbonSegmentIntegral_zero
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    ribbonSegmentIntegral η d hd 0 =
      bandSegmentIntegral η d hd := by
  simp [ribbonSegmentIntegral]

/-- The five (possibly degenerate) square pieces telescope to the complete
clockwise square arc. -/
theorem five_square_segments_eq_arc
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    ribbonSegmentIntegral η d hd 1 +
        ribbonSegmentIntegral η d hd 2 +
        ribbonSegmentIntegral η d hd 3 +
        ribbonSegmentIntegral η d hd 4 +
        ribbonSegmentIntegral η d hd 5 =
      squareArcIntegral η d hd := by
  rw [ribbonSegmentIntegral_eq_squareCell_of_ne_zero η d hd 1 (by decide),
    ribbonSegmentIntegral_eq_squareCell_of_ne_zero η d hd 2 (by decide),
    ribbonSegmentIntegral_eq_squareCell_of_ne_zero η d hd 3 (by decide),
    ribbonSegmentIntegral_eq_squareCell_of_ne_zero η d hd 4 (by decide),
    ribbonSegmentIntegral_eq_squareCell_of_ne_zero η d hd 5 (by decide)]
  unfold squareArcIntegral squareCellIntegral
  by_cases h : successorEnd B d ≤ incomingStart B d
  · have hz2 : segmentLength B d 2 = 0 := by
      simp [segmentLength, h]
    have hz3 : segmentLength B d 3 = 0 := by
      simp [segmentLength, h]
    have hz4 : segmentLength B d 4 = 0 := by
      simp [segmentLength, h]
    have hz5 : segmentLength B d 5 = 0 := by
      simp [segmentLength, h]
    rw [squareBoundary_zero_eq_end_of_length_zero B d 2 hz2,
      squareBoundary_zero_eq_end_of_length_zero B d 3 hz3,
      squareBoundary_zero_eq_end_of_length_zero B d 4 hz4,
      squareBoundary_zero_eq_end_of_length_zero B d 5 hz5]
    simp only [cellIntegral_self, add_zero]
    rw [squareBoundary_one_zero,
      squareBoundary_one_end_of_direct B d h]
  · rw [squareBoundary_one_zero,
      squareBoundary_one_end_eq_two_zero_of_wrap B d h,
      squareBoundary_two_end_eq_three_zero B d h,
      squareBoundary_three_end_eq_four_zero B d h,
      squareBoundary_four_end_eq_five_zero B d h,
      squareBoundary_five_end_of_wrap B d h]
    rw [cellIntegral_add, cellIntegral_add,
      cellIntegral_add, cellIntegral_add]

/-- One literal face-boundary step is an oriented cellular edge plus a
telescoping vertex-square potential. -/
theorem sum_ribbonSegmentIntegral_eq_orientedEdge_add_potential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (d : G.Dart)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (∑ i : Fin 6, ribbonSegmentIntegral η d hd i) =
      orientedEdgeIntegral η d hd - dartPotential η d hd +
        dartPotential η
          (FaceCycles.facePerm B.rotationSystem d)
          (facePerm_component B c d hd) := by
  rw [show
      (∑ i : Fin 6, ribbonSegmentIntegral η d hd i) =
        ribbonSegmentIntegral η d hd 0 +
          ribbonSegmentIntegral η d hd 1 +
          ribbonSegmentIntegral η d hd 2 +
          ribbonSegmentIntegral η d hd 3 +
          ribbonSegmentIntegral η d hd 4 +
          ribbonSegmentIntegral η d hd 5 by
        simp [Fin.sum_univ_succ, Fin.ext_iff]
        ring]
  rw [ribbonSegmentIntegral_zero]
  calc
    bandSegmentIntegral η d hd +
          ribbonSegmentIntegral η d hd 1 +
          ribbonSegmentIntegral η d hd 2 +
          ribbonSegmentIntegral η d hd 3 +
          ribbonSegmentIntegral η d hd 4 +
          ribbonSegmentIntegral η d hd 5 =
        bandSegmentIntegral η d hd +
          (ribbonSegmentIntegral η d hd 1 +
            ribbonSegmentIntegral η d hd 2 +
            ribbonSegmentIntegral η d hd 3 +
            ribbonSegmentIntegral η d hd 4 +
            ribbonSegmentIntegral η d hd 5) := by ring
    _ = bandSegmentIntegral η d hd +
          squareArcIntegral η d hd := by
      rw [five_square_segments_eq_arc]
    _ = orientedEdgeIntegral η d hd - dartPotential η d hd +
          dartPotential η
            (FaceCycles.facePerm B.rotationSystem d)
            (facePerm_component B c d hd) := by
      rw [orientedEdgeIntegral_eq_potential_add_band]
      unfold squareArcIntegral incomingPotential dartPotential
      unfold squareCellIntegral
      rw [cellIntegral_sub η convex_unitSquare
        (componentSquarePoint B c
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (facePerm_component B c d hd))
        (continuous_componentSquareMap B c
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (facePerm_component B c d hd))
        PolygonalSurfaceComponents.squareCenter]
      ring

/-- The square endpoint potentials cancel after one circuit of a face. -/
theorem sum_orientedEdgeIntegral_face_eq_zero
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (hface :
      ∀ d : FaceDart B.rotationSystem f,
        B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (∑ d : FaceDart B.rotationSystem f,
      orientedEdgeIntegral η d (hface d)) = 0 := by
  classical
  have hboundary :=
    sum_ribbonSegmentIntegral_eq_zero η f hface
  have hstep :
      (∑ d : FaceDart B.rotationSystem f,
        ∑ i : Fin 6,
          ribbonSegmentIntegral η d (hface d) i) =
        ∑ d : FaceDart B.rotationSystem f,
          (orientedEdgeIntegral η d (hface d) -
            dartPotential η d (hface d) +
            dartPotential η
              (FaceCycles.facePerm B.rotationSystem d)
              (facePerm_component B c d (hface d))) := by
    apply Finset.sum_congr rfl
    intro d _
    exact
      sum_ribbonSegmentIntegral_eq_orientedEdge_add_potential
        η d (hface d)
  rw [hstep] at hboundary
  have hpot :
      (∑ d : FaceDart B.rotationSystem f,
        dartPotential η
          (FaceCycles.facePerm B.rotationSystem d)
          (facePerm_component B c d (hface d))) =
        ∑ d : FaceDart B.rotationSystem f,
          dartPotential η d (hface d) := by
    simpa only [facePermOnFace, Equiv.coe_fn_mk,
      Subtype.coe_eta] using
      (facePermOnFace B.rotationSystem f).sum_comp
        (fun d : FaceDart B.rotationSystem f =>
          dartPotential η d (hface d))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hpot] at hboundary
  linear_combination hboundary

/-- Retyping a component edge path as a total cellular edge path does not
change its primitive-continuation integral. -/
theorem totalEdgePath_integral_of_mem
    (η : HolomorphicOneForms (ComponentSurface B c))
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    pathPrimValue η
        (PolygonalCellularVertexPaths.edgePath B c e).extend
        (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
      pathPrimValue η
        (PolygonalCellularEdgePaths.edgePath B c e he).extend
        (PolygonalCellularEdgePaths.edgePath B c e he).continuous_extend.continuousOn := by
  rw [PolygonalCellularVertexPaths.edgePath_of_mem B c e he]
  exact pathPrimValue_cast η
    (PolygonalCellularEdgePaths.edgePath B c e he)
    (vertexPoint_eq_center B c he)
    (vertexPoint_eq_center B c
      ((B.rotationSystem.component_sound e).symm.trans he))

/-- The dart-by-dart oriented integral sum is the cellular face
coefficient pairing with the total edge paths. -/
theorem sum_faceEdgeCoeff_mul_edgeIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (hface :
      ∀ d : FaceDart B.rotationSystem f,
        B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (∑ e : G.Edge,
        ((faceEdgeCoeff B.rotationSystem f e : ℤ) : ℂ) *
          pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn) =
      ∑ d : FaceDart B.rotationSystem f,
        orientedEdgeIntegral η d (hface d) := by
  classical
  unfold faceEdgeCoeff
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have he :=
    dartSource_component B c (d : G.Dart) (hface d)
  calc
    (∑ e : G.Edge,
        ((if (d : G.Dart).1 = e
            then dartSign (d : G.Dart) else 0 : ℤ) : ℂ) *
          pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn) =
        (dartSign (d : G.Dart) : ℂ) *
          pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c
              (d : G.Dart).1).extend
            (PolygonalCellularVertexPaths.edgePath B c
              (d : G.Dart).1).continuous_extend.continuousOn := by
      simp
    _ =
        (dartSign (d : G.Dart) : ℂ) *
          pathPrimValue η
            (PolygonalCellularEdgePaths.edgePath B c
              (d : G.Dart).1 he).extend
            (PolygonalCellularEdgePaths.edgePath B c
              (d : G.Dart).1 he).continuous_extend.continuousOn := by
      rw [totalEdgePath_integral_of_mem η (d : G.Dart).1 he]
    _ = orientedEdgeIntegral η d (hface d) := rfl

/-- The exact cellular boundary pairing of every genuine face is zero. -/
theorem faceEdgeIntegral_eq_zero
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (hface :
      ∀ d : FaceDart B.rotationSystem f,
        B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (∑ e : G.Edge,
        ((faceEdgeCoeff B.rotationSystem f e : ℤ) : ℂ) *
          pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn) =
      0 := by
  rw [sum_faceEdgeCoeff_mul_edgeIntegral η f hface]
  exact sum_orientedEdgeIntegral_face_eq_zero η f hface

/-- Darts in one face orbit lie in one rotation-system component. -/
theorem componentOf_eq_of_faceOf_eq
    (R : G.RotationSystem) {d e : G.Dart}
    (hface : R.faceOf d = R.faceOf e) :
    R.componentOf (G.dartVertex d) =
      R.componentOf (G.dartVertex e) := by
  have hd :=
    RibbonCellularGenus.faceComponent_eq_componentOf
      R (R.faceOf d) d rfl
  have he :=
    RibbonCellularGenus.faceComponent_eq_componentOf
      R (R.faceOf d) e hface.symm
  exact hd.symm.trans he

theorem componentOf_faceDart_eq_base
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    B.rotationSystem.componentOf (G.dartVertex d) =
      B.rotationSystem.componentOf
        (G.dartVertex
          (FaceCycles.baseDartOfFace B.rotationSystem f)) := by
  apply componentOf_eq_of_faceOf_eq B.rotationSystem
  exact d.property.trans
    (FaceCycles.faceOf_baseDartOfFace B.rotationSystem f).symm

theorem totalEdgePath_integral_of_not_mem
    (η : HolomorphicOneForms (ComponentSurface B c))
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) ≠ c) :
    pathPrimValue η
        (PolygonalCellularVertexPaths.edgePath B c e).extend
        (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
      0 := by
  rw [PolygonalCellularVertexPaths.edgePath_of_not_mem B c e he,
    pathPrimValue_cast, pathPrimValue_refl]

/-- Expansion of the cellular face coefficient pairing, before making any
component-membership choice. -/
theorem faceCoeff_pair_eq_dart_sum
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face) :
    (∑ e : G.Edge,
        ((faceEdgeCoeff B.rotationSystem f e : ℤ) : ℂ) *
          pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn) =
      ∑ d : FaceDart B.rotationSystem f,
        (dartSign (d : G.Dart) : ℂ) *
          pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c
              (d : G.Dart).1).extend
            (PolygonalCellularVertexPaths.edgePath B c
              (d : G.Dart).1).continuous_extend.continuousOn := by
  classical
  unfold faceEdgeCoeff
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp

/-- A face belonging to another component has zero pairing because every
one of its total cellular edge paths is constant in the chosen component. -/
theorem faceEdgeIntegral_eq_zero_of_not_component
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (hbase :
      B.rotationSystem.componentOf
        (G.dartVertex
          (FaceCycles.baseDartOfFace B.rotationSystem f)) ≠ c) :
    (∑ e : G.Edge,
        ((faceEdgeCoeff B.rotationSystem f e : ℤ) : ℂ) *
          pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn) =
      0 := by
  rw [faceCoeff_pair_eq_dart_sum η f]
  apply Finset.sum_eq_zero
  intro d _
  have hd :
      B.rotationSystem.componentOf (G.dartVertex (d : G.Dart)) ≠ c := by
    intro hdc
    exact hbase ((componentOf_faceDart_eq_base B f d).symm.trans hdc)
  have he :
      B.rotationSystem.componentOf
          (G.source (d : G.Dart).1) ≠ c := by
    intro hec
    exact hd
      ((componentOf_dartVertex_eq_source
        B.rotationSystem (d : G.Dart)).trans hec)
  rw [totalEdgePath_integral_of_not_mem η (d : G.Dart).1 he, mul_zero]

/-- The face-integral field required by the abstract cellular
presentation, including faces outside the selected component and isolated
vertex 2-cells. -/
theorem twoCellEdgeIntegral_eq_zero
    (η : HolomorphicOneForms (ComponentSurface B c))
    (cell : TwoCell B.rotationSystem) :
    (∑ e : G.Edge,
      ((twoCellEdgeCoeff B.rotationSystem cell e : ℤ) : ℂ) *
        pathPrimValue η
          (PolygonalCellularVertexPaths.edgePath B c e).extend
          (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn) =
      0 := by
  classical
  cases cell with
  | inr v =>
      simp [twoCellEdgeCoeff]
  | inl f =>
      simp only [twoCellEdgeCoeff]
      by_cases hbase :
          B.rotationSystem.componentOf
            (G.dartVertex
              (FaceCycles.baseDartOfFace B.rotationSystem f)) = c
      · apply faceEdgeIntegral_eq_zero η f
        intro d
        exact (componentOf_faceDart_eq_base B f d).trans hbase
      · exact faceEdgeIntegral_eq_zero_of_not_component η f hbase

end Period

end PolygonalCellularFacePeriod
end SdpBounds
