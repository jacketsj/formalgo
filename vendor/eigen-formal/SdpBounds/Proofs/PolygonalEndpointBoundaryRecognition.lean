import SdpBounds.Proofs.PolygonalBoundaryCoverage
import SdpBounds.Proofs.PolygonalEndpointSectorTriangles

/-!
# Recognizing sector boundary rays inside raw polygons

A strict interior point of a convex raw polygon lies strictly on the inward
side of every incident endpoint ray.  Hence vanishing transverse coordinate
forces the point onto one of the parametrized polygon sides.  Combined with
the refined-star incidence theorem, this recognizes the precise cyclic
boundary gluing used by the endpoint chart.
-/

namespace SdpBounds
namespace PolygonalEndpointBoundaryRecognition

open PolygonalBoundaryCoverage
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointGeometry
open PolygonalEndpointOrientation
open PolygonalEndpointSectorSupport
open PolygonalGlueClosed
open PolygonalSurfaceInteriors
open PolygonalSurfaceQuotient
open RibbonBoundarySegments

variable {G : Multigraph}

set_option maxHeartbeats 4000000 in
/-- A strict raw-cell interior cannot lie on the supporting line of an
endpoint boundary ray of that cell. -/
theorem rayCrossAt_ne_zero_of_strictRawPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : RawCell B)
    (hxcell :
      PolygonalEndpointSectorSupport.rawCellIndex B x =
        PolygonalEndpointSectorSupport.rawCellIndex B
          (rawPoint B p))
    (hstrict : IsStrictRawPoint B x) :
    rayCrossAt B p x ≠ 0 := by
  intro hzero
  rcases p with ⟨j, right, terminal⟩
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;> cases terminal
  all_goals
    rcases hstrict with
      ⟨w, z, hz, rfl⟩ |
      ⟨e, z, hz, rfl⟩ |
      ⟨f', d', z, hz, rfl⟩ |
      ⟨w, z, hz, rfl⟩
  all_goals
    simp only [PolygonalEndpointSectorSupport.rawCellIndex,
      rawPoint, glueSide, glueLeft, glueRight,
      rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
      Sum.inl.injEq, Sum.inr.injEq,
      Sigma.mk.injEq] at hxcell
  all_goals try contradiction
  all_goals try subst w
  all_goals try subst e
  all_goals try subst f'
  all_goals try subst d'
  all_goals try
    (obtain ⟨rfl, hdd⟩ := hxcell
     cases hdd)
  all_goals
    simp [rayCrossAt, rayDerivative, sideMultiplier,
      sideStart, rawPoint, glueSide, glueLeft, glueRight,
      RibbonBlueprint.dartWidth, glueEndpointParam,
      RibbonBandGluing.squareAttach,
      RibbonBandGluing.bandAttach,
      RibbonBandGluing.squarePoint,
      RibbonBandGluing.bandPoint,
      RibbonBoundarySegments.bandLongBoundary,
      RibbonBoundarySegments.bandLongBoundaryPoint,
      RibbonBoundarySegments.capBaseSegment,
      RibbonBoundarySegments.squareBoundary,
      RibbonBoundarySegments.squareBoundaryPoint,
      CapMetricGluing.faceRightLeg,
      CapMetricGluing.faceLeftLeg,
      CapMetricGluing.rightLeg,
      CapMetricGluing.leftLeg,
      IsoscelesCapTriangle.apex,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.toEuclidean,
      AffineMap.lineMap_apply_module',
      squareSide, squareSidePoint, oppositeSquareSide,
      Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im,
      InOpenUnitSquare, InOpenBandRectangle,
      InOpenFaceTriangle] at *
  all_goals try fin_cases i
  all_goals first | split_ifs at * | skip
  all_goals norm_num at *
  all_goals try
    have hface :=
      faceTriangle_inClosedFacePlane B _ _ z
  all_goals try
    simp only [PolygonalPlanarCoordinates.InClosedFacePlane] at hface
  all_goals try
    have hH : 0 <
        IsoscelesCapTriangle.height
          (RibbonBoundaryGeometry.capRadius B _)
          (RibbonBoundaryGeometry.faceStepLength B _) := by
      exact IsoscelesCapTriangle.height_pos
        (RibbonBoundaryGeometry.capRadius_pos B _)
        (RibbonBoundaryGeometry.faceStepLength_pos B _).le
        (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius
          B _ _)
  all_goals try
    have hR :=
      RibbonBoundaryGeometry.capRadius_pos B _
  all_goals try
    have hL :=
      RibbonBoundaryGeometry.faceStepLength_pos B _
  all_goals try
    have hR' : 0 <
        RibbonBoundaryGeometry.capRadius B f' :=
      RibbonBoundaryGeometry.capRadius_pos B f'
  all_goals try
    simp [ne_of_gt (glueLength_pos B _)] at hzero
  all_goals try
    field_simp [ne_of_gt (B.width_pos _)] at *
  all_goals try
    field_simp [ne_of_gt (glueLength_pos B _)] at *
  all_goals try
    field_simp [ne_of_gt
      (RibbonBoundaryGeometry.faceStepLength_pos B _)] at *
  all_goals try
    field_simp [ne_of_gt
      (RibbonBoundaryGeometry.capRadius_pos B _)] at *
  all_goals ring_nf at *
  all_goals try
    rcases hzero with hzero | hzero
  all_goals try
    have hglue := glueLength_pos B _
  all_goals try omega
  all_goals try
    exact (mul_ne_zero
      (ne_of_gt (glueLength_pos B _)) (by norm_num)) hzero
  all_goals nlinarith

/-- A point in a refined sector piece whose angular coordinate has zero
imaginary part is represented by a literal gluing side. -/
theorem exists_glueSide_of_rayAngularCoord_im_eq_zero
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : PolygonalEndpointLink.Sector B u)
    (p : EndpointFlag B)
    (hp : rawPoint B p = s.1)
    (x : RawCell B)
    (hxPiece :
      x ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B s)
    (him : (rayAngularCoord B p x).im = 0) :
    ∃ (j : GlueIndex B) (right : Bool)
        (t : GlueParam B j),
      x = glueSide B j right t := by
  rcases strictRawPoint_or_glueSide B x with hstrict | hside
  · exfalso
    have hcell :
        PolygonalEndpointSectorSupport.rawCellIndex B x =
          PolygonalEndpointSectorSupport.rawCellIndex B
            (rawPoint B p) := by
      rw [hp]
      exact hxPiece.1.1.2
    have hcross :=
      rayCrossAt_ne_zero_of_strictRawPoint
        B p x hcell hstrict
    have heq :=
      rayCrossAt_eq_norm_mul_im_rayAngularCoord B p x
    rw [him, mul_zero] at heq
    exact hcross heq
  · exact hside

end PolygonalEndpointBoundaryRecognition
end SdpBounds
