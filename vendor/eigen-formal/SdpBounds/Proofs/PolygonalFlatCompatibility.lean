import SdpBounds.Proofs.PolygonalStrictCharts

/-!
# Complex-affine transition formulas for the flat polygonal charts

The seam parameterizations were constructed topologically in the four seam
files.  Here their signed coordinates are compared with the ordinary
complex coordinates on the adjacent open cells.  These literal formulas
are the analytic input for the eventual polygonal atlas.
-/

open scoped ContDiff

namespace SdpBounds
namespace PolygonalFlatCompatibility

open Multigraph
open PolygonalInteriorCharts
open PolygonalPlanarCoordinates
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- Complex-affine change from a square--band seam coordinate to the
adjacent square coordinate. -/
noncomputable def squareBandToSquare
    (B : RibbonBlueprint G) (d : G.Dart) (z : ℂ) : ℂ :=
  (RibbonPlacement.intervalStart B d : ℂ) + z

/-- Complex-affine change from a square--band seam coordinate to the
adjacent band coordinate. -/
noncomputable def squareBandToBand
    (B : RibbonBlueprint G) (d : G.Dart) (z : ℂ) : ℂ :=
  if d.2 = false then Complex.I * z
  else (1 + Complex.I * B.dartWidth d) - Complex.I * z

theorem contDiff_squareBandToSquare
    (B : RibbonBlueprint G) (d : G.Dart) :
    ContDiff ℂ ω (squareBandToSquare B d) := by
  unfold squareBandToSquare
  fun_prop

theorem contDiff_squareBandToBand
    (B : RibbonBlueprint G) (d : G.Dart) :
    ContDiff ℂ ω (squareBandToBand B d) := by
  unfold squareBandToBand
  split_ifs <;> fun_prop

/-- Exact chart transition on the square half of a square--band seam. -/
theorem squareChart_apply_squareBandMap_of_pos
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : PolygonalSquareBandSeam.OffExceptionalDomain B d)
    (hp : 0 < p.1.1.2) :
    PolygonalStrictCharts.squareChart B (G.dartVertex d)
        (PolygonalSquareBandSeam.offExceptionalMap B d p) =
      squareBandToSquare B d
        (PolygonalSquareBandSeam.offExceptionalCoord B d p) := by
  let q : OpenUnitSquareCell :=
    ⟨PolygonalSquareBandSeam.squareNear B d p.1,
      PolygonalSquareBandSeam.squareNear_open_of_pos B d p.1 hp⟩
  have hmap :
      PolygonalSquareBandSeam.offExceptionalMap B d p =
        openSquareMap B (G.dartVertex d) q := by
    simp [PolygonalSquareBandSeam.offExceptionalMap,
      PolygonalSquareBandSeam.seamMap,
      openSquareMap, q, hp.le]
  rw [hmap,
    PolygonalStrictCharts.squareChart_apply_openSquareMap]
  exact
    PolygonalSquareBandSeam.openUnitSquareCoord_squareNear_of_pos
      B d p.1 hp

/-- Exact chart transition on the band half of a square--band seam. -/
theorem bandChart_apply_squareBandMap_of_neg
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : PolygonalSquareBandSeam.OffExceptionalDomain B d)
    (hp : ¬0 ≤ p.1.1.2) :
    PolygonalStrictCharts.bandChart B d.1
        (PolygonalSquareBandSeam.offExceptionalMap B d p) =
      squareBandToBand B d
        (PolygonalSquareBandSeam.offExceptionalCoord B d p) := by
  let q : OpenBandRectangleCell B d.1 :=
    ⟨PolygonalSquareBandSeam.bandNear B d p.1,
      PolygonalSquareBandSeam.bandNear_open_of_neg B d p.1 hp⟩
  have hmap :
      PolygonalSquareBandSeam.offExceptionalMap B d p =
        openBandMap B d.1 q := by
    simp [PolygonalSquareBandSeam.offExceptionalMap,
      PolygonalSquareBandSeam.seamMap,
      openBandMap, q, hp]
  rw [hmap,
    PolygonalStrictCharts.bandChart_apply_openBandMap]
  exact
    PolygonalSquareBandSeam.openBandCoord_bandNear_of_neg
      B d p.1 hp

/-- Complex-affine change from a band--cap seam coordinate to the cap
triangle coordinate. -/
noncomputable def bandCapToCap
    (B : RibbonBlueprint G)
    (d : G.Dart) (z : ℂ) : ℂ :=
  (-(RibbonBoundaryGeometry.faceStepLength B d) / 2 : ℂ) + z

/-- Complex-affine change from a band--cap seam coordinate to the band
rectangle coordinate. -/
noncomputable def bandCapToBand
    (B : RibbonBlueprint G)
    (d : G.Dart) (z : ℂ) : ℂ :=
  if d.2 = false then z + Complex.I * B.width d.1 else 1 - z

theorem contDiff_bandCapToCap
    (B : RibbonBlueprint G) (d : G.Dart) :
    ContDiff ℂ ω (bandCapToCap B d) := by
  unfold bandCapToCap
  fun_prop

theorem contDiff_bandCapToBand
    (B : RibbonBlueprint G) (d : G.Dart) :
    ContDiff ℂ ω (bandCapToBand B d) := by
  unfold bandCapToBand
  split_ifs <;> fun_prop

/-- Exact chart transition on the cap half of a band--cap seam. -/
theorem capTriangleChart_apply_bandCapMap_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalBandCapSeam.OffExceptionalDomain B f d)
    (hp : 0 < p.1.1.2) :
    PolygonalStrictCharts.capTriangleChart B f d
        (PolygonalBandCapSeam.offExceptionalMap B f d p) =
      bandCapToCap B d
        (PolygonalBandCapSeam.offExceptionalCoord B f d p) := by
  let q : OpenFaceTriangle B f d :=
    ⟨PolygonalBandCapSeam.capNear B f d p.1,
      PolygonalBandCapSeam.capNear_open_of_pos B f d p.1 hp⟩
  have hmap :
      PolygonalBandCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f d q := by
    simp [PolygonalBandCapSeam.offExceptionalMap,
      PolygonalBandCapSeam.seamMap, openCapTriangleMap, q, hp.le]
  rw [hmap,
    PolygonalStrictCharts.capTriangleChart_apply_openCapTriangleMap]
  exact PolygonalBandCapSeam.openFaceCoord_capNear_of_pos
    B f d p.1 hp

/-- Exact chart transition on the band half of a band--cap seam. -/
theorem bandChart_apply_bandCapMap_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalBandCapSeam.OffExceptionalDomain B f d)
    (hp : p.1.1.2 < 0) :
    PolygonalStrictCharts.bandChart B (d : G.Dart).1
        (PolygonalBandCapSeam.offExceptionalMap B f d p) =
      bandCapToBand B d
        (PolygonalBandCapSeam.offExceptionalCoord B f d p) := by
  let q : OpenBandRectangleCell B (d : G.Dart).1 :=
    ⟨PolygonalBandCapSeam.bandNear B f d p.1,
      PolygonalBandCapSeam.bandNear_open_of_neg B f d p.1 hp⟩
  have hmap :
      PolygonalBandCapSeam.offExceptionalMap B f d p =
        openBandMap B (d : G.Dart).1 q := by
    simp [PolygonalBandCapSeam.offExceptionalMap,
      PolygonalBandCapSeam.seamMap, openBandMap, q,
      not_le.mpr hp]
  rw [hmap, PolygonalStrictCharts.bandChart_apply_openBandMap]
  exact PolygonalBandCapSeam.openBandCoord_bandNear_of_neg
    B f d p.1 hp

/-- Complex-affine change from a square--cap seam coordinate to the cap
triangle coordinate. -/
noncomputable def squareCapToCap
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) (z : ℂ) : ℂ :=
  (-(RibbonBoundaryGeometry.faceStepLength B d) / 2 +
      RibbonBoundarySegments.segmentOffset B d i : ℂ) + z

/-- Complex-affine change from a square--cap seam coordinate to the
ordinary square coordinate, one formula for each clockwise side. -/
noncomputable def squareCapToSquare
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) (z : ℂ) : ℂ :=
  if i = 1 then
    (RibbonBoundaryGeometry.incomingStart B d : ℂ) - z
  else if i = 2 then
    Complex.I * z
  else if i = 3 then
    Complex.I + z
  else if i = 4 then
    (1 + Complex.I) - Complex.I * z
  else
    1 - z

theorem contDiff_squareCapToCap
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    ContDiff ℂ ω (squareCapToCap B d i) := by
  unfold squareCapToCap
  fun_prop

theorem contDiff_squareCapToSquare
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    ContDiff ℂ ω (squareCapToSquare B d i) := by
  unfold squareCapToSquare
  split_ifs <;> fun_prop

/-- Exact chart transition on the cap half of a square--cap seam. -/
theorem capTriangleChart_apply_squareCapMap_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (p : PolygonalSquareCapSeam.OffExceptionalDomain B f d i)
    (hp : 0 < p.1.1.2) :
    PolygonalStrictCharts.capTriangleChart B f d
        (PolygonalSquareCapSeam.offExceptionalMap B f d i p) =
      squareCapToCap B d i
        (PolygonalSquareCapSeam.offExceptionalCoord B f d i p) := by
  let q : OpenFaceTriangle B f d :=
    ⟨PolygonalSquareCapSeam.capNear B f d i p.1,
      PolygonalSquareCapSeam.capNear_open_of_pos B f d i p.1 hp⟩
  have hmap :
      PolygonalSquareCapSeam.offExceptionalMap B f d i p =
        openCapTriangleMap B f d q := by
    simp [PolygonalSquareCapSeam.offExceptionalMap,
      PolygonalSquareCapSeam.seamMap, openCapTriangleMap, q, hp.le]
  rw [hmap,
    PolygonalStrictCharts.capTriangleChart_apply_openCapTriangleMap]
  exact PolygonalSquareCapSeam.openFaceCoord_capNear_of_pos
    B f d i p.1 hp

/-- Exact chart transition on the square half of a square--cap seam. -/
theorem squareChart_apply_squareCapMap_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (p : PolygonalSquareCapSeam.OffExceptionalDomain B f d i)
    (hp : p.1.1.2 < 0) :
    PolygonalStrictCharts.squareChart B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (PolygonalSquareCapSeam.offExceptionalMap B f d i p) =
      squareCapToSquare B d i
        (PolygonalSquareCapSeam.offExceptionalCoord B f d i p) := by
  let q : OpenUnitSquareCell :=
    ⟨PolygonalSquareCapSeam.squareNear B f d i p.1,
      PolygonalSquareCapSeam.squareNear_open_of_neg B f d i p.1 hp⟩
  have hmap :
      PolygonalSquareCapSeam.offExceptionalMap B f d i p =
        openSquareMap B
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d)) q := by
    simp [PolygonalSquareCapSeam.offExceptionalMap,
      PolygonalSquareCapSeam.seamMap, openSquareMap, q,
      not_le.mpr hp]
  rw [hmap, PolygonalStrictCharts.squareChart_apply_openSquareMap]
  exact PolygonalSquareCapSeam.openUnitSquareCoord_squareNear_of_neg
    B f d i p.1 hp

/-- Complex-affine change from an orientation-corrected cap--cap seam
coordinate to the triangle on the right of the seam. -/
noncomputable def capSeamToRight
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (z : ℂ) : ℂ :=
  let R := RibbonBoundaryGeometry.capRadius B f
  let S := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  (⟨S / (2 * R), -(H / R)⟩ : ℂ) * z + ⟨0, H⟩

/-- Complex-affine change from an orientation-corrected cap--cap seam
coordinate to the triangle on the left of the seam. -/
noncomputable def capSeamToLeft
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (z : ℂ) : ℂ :=
  let k := PolygonalCapSeam.NextDart B f d
  let R := RibbonBoundaryGeometry.capRadius B f
  let S := RibbonBoundaryGeometry.faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  (⟨-(S / (2 * R)), -(H / R)⟩ : ℂ) * z + ⟨0, H⟩

theorem contDiff_capSeamToRight
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    ContDiff ℂ ω (capSeamToRight B f d) := by
  unfold capSeamToRight
  fun_prop

theorem contDiff_capSeamToLeft
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    ContDiff ℂ ω (capSeamToLeft B f d) := by
  unfold capSeamToLeft
  fun_prop

/-- Exact chart transition on the current-triangle half of a cap--cap
seam. -/
theorem capTriangleChart_apply_capSeamMap_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d)
    (hp : 0 < p.1.1.2) :
    PolygonalStrictCharts.capTriangleChart B f d
        (PolygonalCapSeam.offExceptionalMap B f d p) =
      capSeamToRight B f d
        (PolygonalCapSeam.offExceptionalConjCoord B f d p) := by
  let q : OpenFaceTriangle B f d :=
    ⟨PolygonalCapSeam.rightNear B f d p.1,
      PolygonalCapSeam.rightNear_open_of_pos B f d p.1 hp⟩
  have hmap :
      PolygonalCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f d q := by
    simp [PolygonalCapSeam.offExceptionalMap,
      PolygonalCapSeam.seamMap, openCapTriangleMap, q, hp.le]
  rw [hmap,
    PolygonalStrictCharts.capTriangleChart_apply_openCapTriangleMap]
  have hR : RibbonBoundaryGeometry.capRadius B f ≠ 0 :=
    ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f)
  apply Complex.ext <;>
    simp [openFaceCoord, q, PolygonalCapSeam.rightNear,
      PolygonalCapSeam.rightNormalPoint,
      PolygonalCapSeam.offExceptionalConjCoord,
      PolygonalCapSeam.offExceptionalCoord, capSeamToRight,
      Complex.equivRealProdCLM_symm_apply, max_eq_left hp.le,
      Complex.mul_re, Complex.mul_im]
    <;> try simp [Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.div_re,
      Complex.div_im]
    <;> field_simp [hR]
    <;> ring

/-- Exact chart transition on the successor-triangle half of a cap--cap
seam. -/
theorem capTriangleChart_apply_capSeamMap_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d)
    (hp : p.1.1.2 < 0) :
    PolygonalStrictCharts.capTriangleChart B f
        (PolygonalCapSeam.NextDart B f d)
        (PolygonalCapSeam.offExceptionalMap B f d p) =
      capSeamToLeft B f d
        (PolygonalCapSeam.offExceptionalConjCoord B f d p) := by
  let q : OpenFaceTriangle B f
      (PolygonalCapSeam.NextDart B f d) :=
    ⟨PolygonalCapSeam.leftNear B f d p.1,
      PolygonalCapSeam.leftNear_open_of_neg B f d p.1 hp⟩
  have hmap :
      PolygonalCapSeam.offExceptionalMap B f d p =
        openCapTriangleMap B f
          (PolygonalCapSeam.NextDart B f d) q := by
    simp [PolygonalCapSeam.offExceptionalMap,
      PolygonalCapSeam.seamMap, openCapTriangleMap, q,
      not_le.mpr hp]
  rw [hmap,
    PolygonalStrictCharts.capTriangleChart_apply_openCapTriangleMap]
  have hR : RibbonBoundaryGeometry.capRadius B f ≠ 0 :=
    ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f)
  apply Complex.ext <;>
    simp [openFaceCoord, q, PolygonalCapSeam.leftNear,
      PolygonalCapSeam.leftNormalPoint,
      PolygonalCapSeam.offExceptionalConjCoord,
      PolygonalCapSeam.offExceptionalCoord, capSeamToLeft,
      Complex.equivRealProdCLM_symm_apply, min_eq_left hp.le,
      Complex.mul_re, Complex.mul_im]
    <;> try simp [Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.div_re,
      Complex.div_im]
    <;> field_simp [hR]
    <;> ring

end PolygonalFlatCompatibility
end SdpBounds
