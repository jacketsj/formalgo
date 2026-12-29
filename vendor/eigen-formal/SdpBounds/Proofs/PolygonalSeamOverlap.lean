import SdpBounds.Proofs.PolygonalFlatCompatibility
import SdpBounds.Proofs.PolygonalEndpointSectorSupport

/-!
# Recognition of the two open halves of polygonal seam charts

If a seam-chart point also lies in the strict interior of one of its
adjacent cells, its signed transverse coordinate has the corresponding
strict sign.  These facts turn the literal half-chart formulas into exact
formulas on chart-transition domains.
-/

namespace SdpBounds
namespace PolygonalSeamOverlap

open PolygonalInteriorCharts
open PolygonalSurfaceQuotient

variable {G : Multigraph}

private theorem openCapTriangleMap_transport
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    {d k : RibbonCellComplex.FaceDart B.rotationSystem f}
    (h : k = d)
    (q : OpenFaceTriangle B f k) :
    openCapTriangleMap B f d (h ▸ q) =
      openCapTriangleMap B f k q := by
  subst d
  rfl

/-- A square--band seam representative equal to a strict square point has
strictly positive signed depth. -/
theorem squareBand_depth_pos_of_eq_openSquare
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : PolygonalSquareBandSeam.OffExceptionalDomain B d)
    (q : OpenUnitSquareCell)
    (h :
      PolygonalSquareBandSeam.offExceptionalMap B d p =
        openSquareMap B (G.dartVertex d) q) :
    0 < p.1.1.2 := by
  by_cases hp : 0 ≤ p.1.1.2
  · by_contra hpos
    have hzero : p.1.1.2 = 0 := by linarith
    have hraw :
        rawSquare B (G.dartVertex d) q.1 =
          rawSquare B (G.dartVertex d)
            (PolygonalSquareBandSeam.squareNear B d p.1) := by
      apply PolygonalSurfaceInteriors.rawSquare_eq_of_quotient_eq
        B (G.dartVertex d) (G.dartVertex d) q.1
          (PolygonalSquareBandSeam.squareNear B d p.1) q.2
      simpa [PolygonalSquareBandSeam.offExceptionalMap,
        PolygonalSquareBandSeam.seamMap, hp,
        openSquareMap, squareMap] using h.symm
    have hq :
        q.1 =
          PolygonalSquareBandSeam.squareNear B d p.1 := by
      have hsigma := Sum.inl.inj hraw
      simpa using congrArg Sigma.snd hsigma
    have hqy : 0 < q.1.1.2 := q.2.2.2.1
    rw [hq] at hqy
    simp [PolygonalSquareBandSeam.squareNear, hzero] at hqy
  · have hquot :
        quotientMap B (rawSquare B (G.dartVertex d) q.1) =
          quotientMap B
            (rawBand B d.1
              (PolygonalSquareBandSeam.bandNear B d p.1)) := by
      simpa [PolygonalSquareBandSeam.offExceptionalMap,
        PolygonalSquareBandSeam.seamMap, hp,
        openSquareMap, squareMap, bandMap] using h.symm
    have heqv :
        Relation.EqvGen (ElementaryGlue B)
          (rawSquare B (G.dartVertex d) q.1)
          (rawBand B d.1
            (PolygonalSquareBandSeam.bandNear B d p.1)) :=
      Quotient.exact hquot
    have hraw :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
        B (G.dartVertex d) q.1 q.2 heqv
    simp [rawSquare, rawBand] at hraw

/-- A square--band seam representative equal to a strict band point has
strictly negative signed depth. -/
theorem squareBand_depth_neg_of_eq_openBand
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : PolygonalSquareBandSeam.OffExceptionalDomain B d)
    (q : OpenBandRectangleCell B d.1)
    (h :
      PolygonalSquareBandSeam.offExceptionalMap B d p =
        openBandMap B d.1 q) :
    p.1.1.2 < 0 := by
  by_contra hneg
  have hp : 0 ≤ p.1.1.2 := le_of_not_gt hneg
  have hquot :
      quotientMap B (rawBand B d.1 q.1) =
        quotientMap B
          (rawSquare B (G.dartVertex d)
            (PolygonalSquareBandSeam.squareNear B d p.1)) := by
    simpa [PolygonalSquareBandSeam.offExceptionalMap,
      PolygonalSquareBandSeam.seamMap, hp,
      openBandMap, bandMap, squareMap] using h.symm
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawBand B d.1 q.1)
        (rawSquare B (G.dartVertex d)
          (PolygonalSquareBandSeam.squareNear B d p.1)) :=
    Quotient.exact hquot
  have hraw :=
    PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
      B d.1 q.1 q.2 heqv
  simp [rawSquare, rawBand] at hraw

/-- A band--cap seam representative equal to a strict cap-triangle point
has strictly positive signed depth. -/
theorem bandCap_depth_pos_of_eq_openCap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalBandCapSeam.OffExceptionalDomain B f d)
    (q : OpenFaceTriangle B f d)
    (h :
      PolygonalBandCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f d q) :
    0 < p.1.1.2 := by
  by_cases hp : 0 ≤ p.1.1.2
  · by_contra hpos
    have hzero : p.1.1.2 = 0 := by linarith
    have hq :
        q.1 = PolygonalBandCapSeam.capNear B f d p.1 := by
      apply PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
        B f d q.2
      simpa [PolygonalBandCapSeam.offExceptionalMap,
        PolygonalBandCapSeam.seamMap, hp,
        openCapTriangleMap] using h.symm
    have hqy := q.2
    rw [hq] at hqy
    simp [PolygonalSurfaceInteriors.InOpenFaceTriangle,
      PolygonalPlanarCoordinates.InOpenFacePlane,
      PolygonalBandCapSeam.capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      hzero] at hqy
  · have hquot :
        quotientMap B (rawCapTriangle B f d q.1) =
          quotientMap B
            (rawBand B (d : G.Dart).1
              (PolygonalBandCapSeam.bandNear B f d p.1)) := by
      simpa [PolygonalBandCapSeam.offExceptionalMap,
        PolygonalBandCapSeam.seamMap, hp,
        openCapTriangleMap, capTriangleMap, bandMap] using h.symm
    have heqv :
        Relation.EqvGen (ElementaryGlue B)
          (rawCapTriangle B f d q.1)
          (rawBand B (d : G.Dart).1
            (PolygonalBandCapSeam.bandNear B f d p.1)) :=
      Quotient.exact hquot
    have hraw :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
        B f d q.1 q.2 heqv
    simp [rawCapTriangle, rawBand] at hraw

/-- A band--cap seam representative equal to a strict band point has
strictly negative signed depth. -/
theorem bandCap_depth_neg_of_eq_openBand
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalBandCapSeam.OffExceptionalDomain B f d)
    (q : OpenBandRectangleCell B (d : G.Dart).1)
    (h :
      PolygonalBandCapSeam.offExceptionalMap B f d p =
        openBandMap B (d : G.Dart).1 q) :
    p.1.1.2 < 0 := by
  by_contra hneg
  have hp : 0 ≤ p.1.1.2 := le_of_not_gt hneg
  have hquot :
      quotientMap B (rawBand B (d : G.Dart).1 q.1) =
        quotientMap B
          (rawCapTriangle B f d
            (PolygonalBandCapSeam.capNear B f d p.1)) := by
    simpa [PolygonalBandCapSeam.offExceptionalMap,
      PolygonalBandCapSeam.seamMap, hp,
      openBandMap, bandMap, capTriangleMap] using h.symm
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawBand B (d : G.Dart).1 q.1)
        (rawCapTriangle B f d
          (PolygonalBandCapSeam.capNear B f d p.1)) :=
    Quotient.exact hquot
  have hraw :=
    PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
      B (d : G.Dart).1 q.1 q.2 heqv
  simp [rawCapTriangle, rawBand] at hraw

/-- A square--cap seam representative equal to its strict cap triangle has
strictly positive signed depth. -/
theorem squareCap_depth_pos_of_eq_openCap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (p : PolygonalSquareCapSeam.OffExceptionalDomain B f d i)
    (q : OpenFaceTriangle B f d)
    (h :
      PolygonalSquareCapSeam.offExceptionalMap B f d i p =
        openCapTriangleMap B f d q) :
    0 < p.1.1.2 := by
  by_cases hp : 0 ≤ p.1.1.2
  · by_contra hpos
    have hzero : p.1.1.2 = 0 := by linarith
    have hq :
        q.1 =
          PolygonalSquareCapSeam.capNear B f d i p.1 := by
      apply PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
        B f d q.2
      simpa [PolygonalSquareCapSeam.offExceptionalMap,
        PolygonalSquareCapSeam.seamMap, hp,
        openCapTriangleMap] using h.symm
    have hqy := q.2
    rw [hq] at hqy
    simp [PolygonalSurfaceInteriors.InOpenFaceTriangle,
      PolygonalSquareCapSeam.capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      hzero] at hqy
  · have hquot :
        quotientMap B (rawCapTriangle B f d q.1) =
          quotientMap B
            (rawSquare B
              (G.dartVertex
                (FaceCycles.facePerm B.rotationSystem d))
              (PolygonalSquareCapSeam.squareNear B f d i p.1)) := by
      simpa [PolygonalSquareCapSeam.offExceptionalMap,
        PolygonalSquareCapSeam.seamMap, hp,
        openCapTriangleMap, capTriangleMap, squareMap] using h.symm
    have heqv :
        Relation.EqvGen (ElementaryGlue B)
          (rawCapTriangle B f d q.1)
          (rawSquare B
            (G.dartVertex
              (FaceCycles.facePerm B.rotationSystem d))
            (PolygonalSquareCapSeam.squareNear B f d i p.1)) :=
      Quotient.exact hquot
    have hraw :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
        B f d q.1 q.2 heqv
    simp [rawCapTriangle, rawSquare] at hraw

/-- A square--cap seam representative equal to its strict square point has
strictly negative signed depth. -/
theorem squareCap_depth_neg_of_eq_openSquare
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (p : PolygonalSquareCapSeam.OffExceptionalDomain B f d i)
    (q : OpenUnitSquareCell)
    (h :
      PolygonalSquareCapSeam.offExceptionalMap B f d i p =
        openSquareMap B
          (G.dartVertex
            (FaceCycles.facePerm B.rotationSystem d)) q) :
    p.1.1.2 < 0 := by
  by_contra hneg
  have hp : 0 ≤ p.1.1.2 := le_of_not_gt hneg
  have hquot :
      quotientMap B
          (rawSquare B
            (G.dartVertex
              (FaceCycles.facePerm B.rotationSystem d)) q.1) =
        quotientMap B
          (rawCapTriangle B f d
            (PolygonalSquareCapSeam.capNear B f d i p.1)) := by
    simpa [PolygonalSquareCapSeam.offExceptionalMap,
      PolygonalSquareCapSeam.seamMap, hp,
      openSquareMap, squareMap, capTriangleMap] using h.symm
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawSquare B
          (G.dartVertex
            (FaceCycles.facePerm B.rotationSystem d)) q.1)
        (rawCapTriangle B f d
          (PolygonalSquareCapSeam.capNear B f d i p.1)) :=
    Quotient.exact hquot
  have hraw :=
    PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
      B _ q.1 q.2 heqv
  simp [rawCapTriangle, rawSquare] at hraw

private theorem not_open_capSeam_rightNear_of_zero
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.SeamDomain B f d)
    (hp : p.1.2 = 0) :
    ¬PolygonalSurfaceInteriors.InOpenFaceTriangle B f d
      (PolygonalCapSeam.rightNear B f d p) := by
  intro hopen
  let R := RibbonBoundaryGeometry.capRadius B f
  let S := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := RibbonBoundaryGeometry.capRadius_pos B f
  have hS : 0 < S :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have htri : S < 2 * R :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR hS.le htri
  change
    PolygonalPlanarCoordinates.InOpenFacePlane B f d
      (PolygonalCapSeam.rightNormalPoint B f d
        p.1.1 (max p.1.2 0)) at hopen
  unfold PolygonalPlanarCoordinates.InOpenFacePlane at hopen
  rw [max_eq_left hp.ge] at hopen
  have hlast := hopen.2.2
  unfold PolygonalCapSeam.rightNormalPoint at hlast
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlast
  have heq :
      H * (S / 2 - (p.1.1 * S / (2 * R) - p.1.2 * H / R)) -
          (S / 2) *
            (H * (1 - p.1.1 / R) - p.1.2 * S / (2 * R)) =
        p.1.2 * R := by
    field_simp [ne_of_gt hR] at hHsq ⊢
    nlinarith
  rw [heq, hp] at hlast
  simp at hlast

/-- A cap--cap seam point which lies in the strict interior of the current
triangle cannot have zero signed depth. -/
theorem capSeam_depth_ne_zero_of_eq_openCurrent
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d)
    (q : OpenFaceTriangle B f d)
    (h :
      PolygonalCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f d q) :
    p.1.1.2 ≠ 0 := by
  intro hzero
  have hp : 0 ≤ p.1.1.2 := hzero.ge
  have hq :
      q.1 = PolygonalCapSeam.rightNear B f d p.1 := by
    apply PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
      B f d q.2
    simpa [PolygonalCapSeam.offExceptionalMap,
      PolygonalCapSeam.seamMap, hp,
      openCapTriangleMap] using h.symm
  have hqopen := q.2
  rw [hq] at hqopen
  exact not_open_capSeam_rightNear_of_zero
    B f d p.1 hzero hqopen

/-- If the negative half of a cap seam lies in the strict current triangle,
then the successor triangle is literally the current triangle. -/
theorem capSeam_nextDart_eq_of_neg_eq_openCurrent
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d)
    (q : OpenFaceTriangle B f d)
    (hp : p.1.1.2 < 0)
    (h :
      PolygonalCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f d q) :
    PolygonalCapSeam.NextDart B f d = d := by
  have hopen :=
    PolygonalCapSeam.leftNear_open_of_neg B f d p.1 hp
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f d q.1)
        (rawCapTriangle B f
          (PolygonalCapSeam.NextDart B f d)
          (PolygonalCapSeam.leftNear B f d p.1)) := by
    have hquot :
        quotientMap B (rawCapTriangle B f d q.1) =
          quotientMap B
            (rawCapTriangle B f
              (PolygonalCapSeam.NextDart B f d)
              (PolygonalCapSeam.leftNear B f d p.1)) := by
      simpa [PolygonalCapSeam.offExceptionalMap,
        PolygonalCapSeam.seamMap, not_le.mpr hp,
        openCapTriangleMap, capTriangleMap] using h.symm
    exact Quotient.exact hquot
  have hraw :=
    PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
      B f d q.1 q.2 heqv
  have hcell :=
    congrArg (PolygonalEndpointSectorSupport.rawCellIndex B) hraw
  simpa [PolygonalEndpointSectorSupport.rawCellIndex,
    rawCapTriangle] using hcell

/-- A cap--cap seam point which lies in the strict successor triangle
cannot have zero signed depth. -/
theorem capSeam_depth_ne_zero_of_eq_openNext
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d)
    (q :
      OpenFaceTriangle B f
        (PolygonalCapSeam.NextDart B f d))
    (h :
      PolygonalCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f
          (PolygonalCapSeam.NextDart B f d) q) :
    p.1.1.2 ≠ 0 := by
  intro hzero
  have hp : 0 ≤ p.1.1.2 := hzero.ge
  have hquot :
      quotientMap B
          (rawCapTriangle B f
            (PolygonalCapSeam.NextDart B f d) q.1) =
        quotientMap B
          (rawCapTriangle B f d
            (PolygonalCapSeam.rightNear B f d p.1)) := by
    simpa [PolygonalCapSeam.offExceptionalMap,
      PolygonalCapSeam.seamMap, hp,
      openCapTriangleMap, capTriangleMap] using h.symm
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f
          (PolygonalCapSeam.NextDart B f d) q.1)
        (rawCapTriangle B f d
          (PolygonalCapSeam.rightNear B f d p.1)) :=
    Quotient.exact hquot
  have hraw :=
    PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
      B f (PolygonalCapSeam.NextDart B f d)
      q.1 q.2 heqv
  have hcell :=
    congrArg (PolygonalEndpointSectorSupport.rawCellIndex B) hraw
  have hd :
      PolygonalCapSeam.NextDart B f d = d := by
    simpa [PolygonalEndpointSectorSupport.rawCellIndex,
      rawCapTriangle] using hcell.symm
  have hcur :
      PolygonalCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f d
          (hd ▸ q) := by
    exact h.trans
      (openCapTriangleMap_transport B f hd q).symm
  exact
    (capSeam_depth_ne_zero_of_eq_openCurrent
      B f d p (hd ▸ q) hcur) hzero

/-- If the positive half of a cap seam lies in the strict successor
triangle, then the successor triangle is literally the current triangle. -/
theorem capSeam_nextDart_eq_of_pos_eq_openNext
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d)
    (q :
      OpenFaceTriangle B f
        (PolygonalCapSeam.NextDart B f d))
    (hp : 0 < p.1.1.2)
    (h :
      PolygonalCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f
          (PolygonalCapSeam.NextDart B f d) q) :
    PolygonalCapSeam.NextDart B f d = d := by
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f
          (PolygonalCapSeam.NextDart B f d) q.1)
        (rawCapTriangle B f d
          (PolygonalCapSeam.rightNear B f d p.1)) := by
    have hquot :
        quotientMap B
            (rawCapTriangle B f
              (PolygonalCapSeam.NextDart B f d) q.1) =
          quotientMap B
            (rawCapTriangle B f d
              (PolygonalCapSeam.rightNear B f d p.1)) := by
      simpa [PolygonalCapSeam.offExceptionalMap,
        PolygonalCapSeam.seamMap, hp.le,
        openCapTriangleMap, capTriangleMap] using h.symm
    exact Quotient.exact hquot
  have hraw :=
    PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
      B f (PolygonalCapSeam.NextDart B f d)
      q.1 q.2 heqv
  have hcell :=
    congrArg (PolygonalEndpointSectorSupport.rawCellIndex B) hraw
  simpa [PolygonalEndpointSectorSupport.rawCellIndex,
    rawCapTriangle] using hcell.symm

end PolygonalSeamOverlap
end SdpBounds
