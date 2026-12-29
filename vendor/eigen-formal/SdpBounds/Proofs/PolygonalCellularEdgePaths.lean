import SdpBounds.Proofs.PolygonalCellPaths
import SdpBounds.Proofs.PolygonalRibbonStrip

/-!
# Cellular edge paths in a polygonal component

For an edge in a fixed rotation-system component, its cellular path starts
at the centre of the source square, crosses the source seam, the middle of
the literal band, and the target seam, and ends at the target-square
centre.  The definitions in this file have literal endpoints, so they can
be used directly as the edge paths in the cellular period presentation.
-/

noncomputable section

open scoped unitInterval

namespace SdpBounds
namespace PolygonalCellularEdgePaths

open Multigraph
open PolygonalCellPaths
open PolygonalRibbonStrip
open PolygonalSurfaceComponents
open PolygonalSurfaceQuotient

variable {G : Multigraph}

noncomputable def zeroI : unitInterval :=
  ⟨0, by norm_num⟩

noncomputable def oneI : unitInterval :=
  ⟨1, by norm_num⟩

noncomputable def halfI : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- A point of a vertex square, restricted to its component surface. -/
noncomputable def componentSquarePoint
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p : RibbonBandGluing.UnitSquareCell) :
    ComponentSurface B c :=
  ⟨squareMap B v p, by simpa using hv⟩

theorem continuous_componentSquareMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    Continuous (componentSquarePoint B c v hv) :=
  Continuous.subtype_mk (continuous_squareMap B v) _

/-- A point of an edge band, restricted to its component surface. -/
noncomputable def componentBandPoint
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he :
      B.rotationSystem.componentOf (G.source e) = c)
    (p : RibbonBandGluing.BandRectangleCell B e) :
    ComponentSurface B c :=
  ⟨bandMap B e p, by simpa using he⟩

theorem continuous_componentBandMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he :
      B.rotationSystem.componentOf (G.source e) = c) :
    Continuous (componentBandPoint B c e he) :=
  Continuous.subtype_mk (continuous_bandMap B e) _

/-- Affine connector inside a vertex square, with codomain restricted to
the chosen component. -/
noncomputable def componentSquarePath
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p q : RibbonBandGluing.UnitSquareCell) :
    Path (componentSquarePoint B c v hv p)
      (componentSquarePoint B c v hv q) :=
  (convexPath convex_unitSquare p q).map
    (continuous_componentSquareMap B c v hv)

/-- Affine connector inside an edge band. -/
noncomputable def componentBandPath
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p q : RibbonBandGluing.BandRectangleCell B e) :
    Path (componentBandPoint B c e he p)
      (componentBandPoint B c e he q) :=
  (convexPath (convex_bandRectangle B e) p q).map
    (continuous_componentBandMap B c e he)

/-- Midpoint of one square--band attachment interval. -/
noncomputable def attachmentMidpoint
    (B : RibbonBlueprint G) (d : G.Dart) :
    RibbonBandGluing.AttachmentParam B d :=
  ⟨B.dartWidth d / 2, by
    exact div_nonneg (B.width_pos d.1).le (by norm_num),
    by
      change B.width d.1 / 2 ≤ B.width d.1
      linarith [B.width_pos d.1]⟩

noncomputable def attachmentZero
    (B : RibbonBlueprint G) (d : G.Dart) :
    RibbonBandGluing.AttachmentParam B d :=
  ⟨0, le_rfl, (B.width_pos d.1).le⟩

noncomputable def attachmentEnd
    (B : RibbonBlueprint G) (d : G.Dart) :
    RibbonBandGluing.AttachmentParam B d :=
  ⟨B.dartWidth d, (B.width_pos d.1).le, le_rfl⟩

/-- The source seam midpoint is literally the same quotient point when
viewed from its square and its band. -/
theorem sourceMidpoint_eq_band
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    componentSquarePoint B c (G.source e) he
        (RibbonBandGluing.squareAttach B (e, false)
          (attachmentMidpoint B (e, false))) =
      componentBandPoint B c e he
        (RibbonBandGluing.bandAttach B (e, false)
          (attachmentMidpoint B (e, false))) := by
  apply Subtype.ext
  exact square_band_eq B (e, false) (attachmentMidpoint B (e, false))

/-- The target seam midpoint is literally the same quotient point when
viewed from its square and its band. -/
theorem targetMidpoint_eq_band
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    componentSquarePoint B c (G.target e)
        ((B.rotationSystem.component_sound e).symm.trans he)
        (RibbonBandGluing.squareAttach B (e, true)
          (attachmentMidpoint B (e, true))) =
      componentBandPoint B c e he
        (RibbonBandGluing.bandAttach B (e, true)
          (attachmentMidpoint B (e, true))) := by
  apply Subtype.ext
  exact square_band_eq B (e, true) (attachmentMidpoint B (e, true))

/-- Source-square endpoint of the strip centreline. -/
noncomputable def sourceAnchor
    (B : RibbonBlueprint G) (e : G.Edge) :
    RibbonBandGluing.UnitSquareCell :=
  sourceCollarCell B e (zeroI, halfI)

/-- Target-square endpoint of the strip centreline. -/
noncomputable def targetAnchor
    (B : RibbonBlueprint G) (e : G.Edge) :
    RibbonBandGluing.UnitSquareCell :=
  targetCollarCell B e (oneI, halfI)

theorem sourceAnchor_eq_strip
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    componentSquarePoint B c (G.source e) he (sourceAnchor B e) =
      componentStripMap B c e he (zeroI, halfI) := by
  apply Subtype.ext
  simp [componentSquarePoint, componentStripMap, stripMap, sourceAnchor,
    sourceMap, zeroI]

theorem targetAnchor_eq_strip
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    componentSquarePoint B c (G.target e)
        ((B.rotationSystem.component_sound e).symm.trans he)
        (targetAnchor B e) =
      componentStripMap B c e he (oneI, halfI) := by
  apply Subtype.ext
  change
    squareMap B (G.target e) (targetAnchor B e) =
      stripMap B e (oneI, halfI)
  rw [stripMap, if_neg (by norm_num [oneI]),
    if_neg (by norm_num [oneI])]
  rfl

/-- The fixed-transverse-coordinate path through the complete physical
strip. -/
noncomputable def stripCenterPath
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    Path
      (componentStripMap B c e he (zeroI, halfI))
      (componentStripMap B c e he (oneI, halfI)) where
  toFun t := componentStripMap B c e he (t, halfI)
  source' := rfl
  target' := rfl
  continuous_toFun :=
    (continuous_componentStripMap B c e he).comp
      (by fun_prop)

/-- Centre of the square belonging to `v`, restricted to component `c`. -/
noncomputable def vertexCenter
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    ComponentSurface B c :=
  componentSquarePoint B c v hv
    PolygonalSurfaceComponents.squareCenter

/-- Literal cellular path of an edge whose source lies in `c`.  Choosing a
three-piece affine path makes its period comparison with either long side
of the band a direct convex-cell telescoping calculation. -/
noncomputable def edgePath
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    Path (vertexCenter B c (G.source e) he)
      (vertexCenter B c (G.target e)
        ((B.rotationSystem.component_sound e).symm.trans he)) :=
  let sourceConnector :=
    componentSquarePath B c (G.source e) he
      PolygonalSurfaceComponents.squareCenter
      (RibbonBandGluing.squareAttach B (e, false)
        (attachmentMidpoint B (e, false)))
  let bandConnector :=
    componentBandPath B c e he
      (RibbonBandGluing.bandAttach B (e, false)
        (attachmentMidpoint B (e, false)))
      (RibbonBandGluing.bandAttach B (e, true)
        (attachmentMidpoint B (e, true)))
  let targetConnector :=
    componentSquarePath B c (G.target e)
      ((B.rotationSystem.component_sound e).symm.trans he)
      (RibbonBandGluing.squareAttach B (e, true)
        (attachmentMidpoint B (e, true)))
      PolygonalSurfaceComponents.squareCenter
  (sourceConnector.cast rfl
      (sourceMidpoint_eq_band B c e he).symm).trans
    (bandConnector.trans
      (targetConnector.cast
        (targetMidpoint_eq_band B c e he).symm rfl))

end PolygonalCellularEdgePaths
end SdpBounds
