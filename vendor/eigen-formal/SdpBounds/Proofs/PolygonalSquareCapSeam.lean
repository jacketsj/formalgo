import SdpBounds.Proofs.PolygonalGlueBounded
import SdpBounds.Proofs.PolygonalPlanarCoordinates
import Mathlib.Topology.Piecewise

/-!
# Literal Euclidean charts across square--cap seams

Each positive marked cap-base segment is paired with one straight piece of
a vertex-square boundary.  Arclength on that segment and signed inward
depth give a literal two-sided collar away from its endpoints.
-/

namespace SdpBounds
namespace PolygonalSquareCapSeam

open Multigraph
open PolygonalSurfaceQuotient
open RibbonBoundarySegments
open RibbonCellComplex
open RibbonBoundaryGeometry

variable {G : Multigraph}

abbrev PositiveSquareSegment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  PolygonalGlueClosed.PositiveSquareSegment B f d

/-- Open signed normal-coordinate domain across a square--cap seam.
Positive depth lies in the cap and negative depth in the square. -/
abbrev SeamDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :=
  {p : ℝ × ℝ //
    0 < p.1 ∧ p.1 < segmentLength B d i ∧
      -1 < p.2 ∧
      0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
              (segmentOffset B d i + p.1) -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2 ∧
      0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
              (RibbonBoundaryGeometry.faceStepLength B d -
                (segmentOffset B d i + p.1)) -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2}

theorem isOpen_seamDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    IsOpen
      {p : ℝ × ℝ |
        0 < p.1 ∧ p.1 < segmentLength B d i ∧
          -1 < p.2 ∧
          0 <
            IsoscelesCapTriangle.height
                (RibbonBoundaryGeometry.capRadius B f)
                (RibbonBoundaryGeometry.faceStepLength B d) *
                  (segmentOffset B d i + p.1) -
              (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2 ∧
          0 <
            IsoscelesCapTriangle.height
                (RibbonBoundaryGeometry.capRadius B f)
                (RibbonBoundaryGeometry.faceStepLength B d) *
                  (RibbonBoundaryGeometry.faceStepLength B d -
                    (segmentOffset B d i + p.1)) -
              (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2} := by
  have h₁ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {p : ℝ × ℝ |
      p.1 < segmentLength B d i} :=
    isOpen_lt continuous_fst continuous_const
  have h₃ : IsOpen {p : ℝ × ℝ | (-1 : ℝ) < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have h₄ : IsOpen {p : ℝ × ℝ |
      (0 : ℝ) <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
              (segmentOffset B d i + p.1) -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h₅ : IsOpen {p : ℝ × ℝ |
      (0 : ℝ) <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
              (RibbonBoundaryGeometry.faceStepLength B d -
                (segmentOffset B d i + p.1)) -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  simpa only [Set.setOf_and] using
    h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))

private theorem capNear_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) :
    PolygonalPlanarCoordinates.baseNormalPoint B d
        (segmentOffset B d i + p.1.1) (max p.1.2 0) ∈
      convexHull ℝ
        (CapMetricGluing.vertexSet
          (RibbonBoundaryGeometry.capRadius B f)
          (RibbonBoundaryGeometry.faceStepLength B d)) := by
  apply PolygonalPlanarCoordinates.baseNormalPoint_mem_triangle
  · exact le_max_right _ _
  · by_cases hp : 0 ≤ p.1.2
    · rw [max_eq_left hp]
      exact p.2.2.2.2.1.le
    · rw [max_eq_right (le_of_not_ge hp)]
      have hH :=
        IsoscelesCapTriangle.height_pos
          (RibbonBoundaryGeometry.capRadius_pos B f)
          (RibbonBoundaryGeometry.faceStepLength_pos B d).le
          (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius
            B f d)
      have hoff := segmentOffset_nonneg B d i
      nlinarith [p.2.1]
  · by_cases hp : 0 ≤ p.1.2
    · rw [max_eq_left hp]
      exact p.2.2.2.2.2.le
    · rw [max_eq_right (le_of_not_ge hp)]
      have hH :=
        IsoscelesCapTriangle.height_pos
          (RibbonBoundaryGeometry.capRadius_pos B f)
          (RibbonBoundaryGeometry.faceStepLength_pos B d).le
          (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius
            B f d)
      have hbound := segmentOffset_add_length_le B d i
      nlinarith [p.2.2.1]

/-- Cap representative, with negative signed depth clamped to the base. -/
noncomputable def capNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    SeamDomain B f d i → CapMetricGluing.FaceTriangle B f d :=
  fun p =>
    ⟨PolygonalPlanarCoordinates.baseNormalPoint B d
        (segmentOffset B d i + p.1.1) (max p.1.2 0),
      capNear_mem B f d i p⟩

theorem continuous_capNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Continuous (capNear B f d i) := by
  apply Continuous.subtype_mk
  unfold PolygonalPlanarCoordinates.baseNormalPoint
  fun_prop

/-- Inward normal extension of the `i`th straight square-boundary piece.
The signed depth is nonpositive on the square side. -/
noncomputable def squareNearPoint
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (t s : ℝ) : ℝ × ℝ :=
  if i = 1 then
    (incomingStart B d - t, -min s 0)
  else if i = 2 then
    (-min s 0, t)
  else if i = 3 then
    (t, 1 + min s 0)
  else if i = 4 then
    (1 + min s 0, 1 - t)
  else
    (1 - t, -min s 0)

private theorem squareNear_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) :
    RibbonBandGluing.InUnitSquare
      (squareNearPoint B d i p.1.1 p.1.2) := by
  have ht0 : 0 ≤ p.1.1 := p.2.1.le
  have htL : p.1.1 ≤ segmentLength B d i := p.2.2.1.le
  have hs0 : min p.1.2 0 ≤ 0 := min_le_right _ _
  have hs1 : -1 < min p.1.2 0 :=
    lt_min p.2.2.2.1 (by norm_num)
  have hneg0 : 0 ≤ -min p.1.2 0 := by linarith
  have hneg1 : -min p.1.2 0 ≤ 1 := by linarith
  have hadd0 : 0 ≤ 1 + min p.1.2 0 := by linarith
  have hadd1 : 1 + min p.1.2 0 ≤ 1 := by linarith
  let t : SegmentParam B d i :=
    ⟨p.1.1, ht0, htL⟩
  have hbase := squareBoundaryPoint_mem B d i t
  rcases hbase with ⟨hx0, hx1, hy0, hy1⟩
  rcases i with ⟨i, hi0, hiL⟩
  fin_cases i <;>
    simp [squareNearPoint, squareBoundaryPoint, Fin.ext_iff,
      RibbonBandGluing.InUnitSquare] at hi0 hx0 hx1 hy0 hy1 ⊢ <;>
    dsimp [t] at hx0 hx1 hy0 hy1 <;>
    aesop

/-- Square representative, with positive signed depth clamped to the
common boundary side. -/
noncomputable def squareNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    SeamDomain B f d i → RibbonBandGluing.UnitSquareCell :=
  fun p =>
    ⟨squareNearPoint B d i p.1.1 p.1.2,
      squareNear_mem B f d i p⟩

private theorem continuous_squareNearPoint
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    Continuous (fun p : ℝ × ℝ =>
      squareNearPoint B d i p.1 p.2) := by
  fin_cases i <;>
    simp [squareNearPoint, Fin.ext_iff] <;>
    constructor <;> fun_prop

theorem continuous_squareNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Continuous (squareNear B f d i) := by
  exact Continuous.subtype_mk
    ((continuous_squareNearPoint B d i).comp continuous_subtype_val) _

private theorem capNear_eq_capBaseSegment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : p.1.2 = 0) :
    capNear B f d i p =
      capBaseSegment B f d i
        ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩ := by
  apply Subtype.ext
  have hs :
      RibbonBoundaryGeometry.faceStepLength B d ≠ 0 :=
    ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B d)
  ext k
  fin_cases k
  · simp [capNear, PolygonalPlanarCoordinates.baseNormalPoint,
      capBaseSegment, AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase, hp]
    field_simp [hs]
    ring
  · simp [capNear, PolygonalPlanarCoordinates.baseNormalPoint,
      capBaseSegment, AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase, hp]

private theorem squareNear_eq_squareBoundary
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : p.1.2 = 0) :
    squareNear B f d i p =
      squareBoundary B d i
        ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩ := by
  apply Subtype.ext
  rcases i with ⟨i, hi0, hiL⟩
  fin_cases i <;>
    simp [squareNear, squareNearPoint, squareBoundary,
      squareBoundaryPoint, hp, Fin.ext_iff] at hi0 ⊢

theorem quotient_squareNear_eq_capNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : p.1.2 = 0) :
    squareMap B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareNear B f d i p) =
      capTriangleMap B f d (capNear B f d i p) := by
  let t : SegmentParam B d i :=
    ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
  rw [squareNear_eq_squareBoundary B f d i p hp,
    capNear_eq_capBaseSegment B f d i p hp]
  exact square_cap_eq B f d i i.property.1 i.property.2 t

/-- Map from signed square--cap collar coordinates to the polygonal
quotient. -/
noncomputable def seamMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    SeamDomain B f d i → PolygonalSurface B :=
  fun p =>
    if 0 ≤ p.1.2 then
      capTriangleMap B f d (capNear B f d i p)
    else
      squareMap B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareNear B f d i p)

theorem continuous_seamMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Continuous (seamMap B f d i) := by
  unfold seamMap
  apply Continuous.if_le
  · exact (continuous_capTriangleMap B f d).comp
      (continuous_capNear B f d i)
  · exact
      (continuous_squareMap B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))).comp
        (continuous_squareNear B f d i)
  · exact continuous_const
  · fun_prop
  · intro p hp
    exact (quotient_squareNear_eq_capNear B f d i p hp.symm).symm

theorem capNear_open_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : 0 < p.1.2) :
    PolygonalSurfaceInteriors.InOpenFaceTriangle B f d
      (capNear B f d i p) := by
  have hopen :=
    PolygonalPlanarCoordinates.baseNormalPoint_inOpenFacePlane
      B f d (segmentOffset B d i + p.1.1) p.1.2 hp
        p.2.2.2.2.1 p.2.2.2.2.2
  simpa [capNear, max_eq_left hp.le,
    PolygonalSurfaceInteriors.InOpenFaceTriangle,
    PolygonalPlanarCoordinates.InOpenFacePlane] using hopen

theorem squareNear_open_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : p.1.2 < 0) :
    PolygonalSurfaceInteriors.InOpenUnitSquare
      (squareNear B f d i p) := by
  have ht0 := p.2.1
  have htL := p.2.2.1
  have hs0 : min p.1.2 0 = p.1.2 := min_eq_left hp.le
  have hdepth0 : 0 < -min p.1.2 0 := by rw [hs0]; linarith
  have hdepth1 : -min p.1.2 0 < 1 := by
    rw [hs0]
    linarith [p.2.2.2.1]
  have hadd0 : 0 < 1 + min p.1.2 0 := by
    rw [hs0]
    linarith [p.2.2.2.1]
  have hadd1 : 1 + min p.1.2 0 < 1 := by rw [hs0]; linarith
  have hin0 := incomingStart_nonneg B d
  have hin1 := incomingStart_le_one B d
  have hnext0 := successorEnd_nonneg B d
  have hnext1 := successorEnd_le_one B d
  rcases i with ⟨i, hi0, hiL⟩
  by_cases hwrap : successorEnd B d ≤ incomingStart B d
  · fin_cases i
    · exact False.elim (hi0 rfl)
    · change
        0 < incomingStart B d - p.1.1 ∧
          incomingStart B d - p.1.1 < 1 ∧
          0 < -min p.1.2 0 ∧ -min p.1.2 0 < 1
      have htL' :
          p.1.1 <
            incomingStart B d - successorEnd B d := by
        simpa [segmentLength, hwrap] using htL
      exact ⟨by linarith, by linarith, hdepth0, hdepth1⟩
    · have hzero : segmentLength B d (2 : Fin 6) = 0 := by
        norm_num [segmentLength, Fin.ext_iff, hwrap]
      have hiL' : 0 < segmentLength B d (2 : Fin 6) := by
        simpa using hiL
      exact False.elim (by rw [hzero] at hiL'; linarith)
    · have hzero : segmentLength B d (3 : Fin 6) = 0 := by
        norm_num [segmentLength, Fin.ext_iff, hwrap]
      have hiL' : 0 < segmentLength B d (3 : Fin 6) := by
        simpa using hiL
      exact False.elim (by rw [hzero] at hiL'; linarith)
    · have hzero : segmentLength B d (4 : Fin 6) = 0 := by
        norm_num [segmentLength, Fin.ext_iff, hwrap]
      have hiL' : 0 < segmentLength B d (4 : Fin 6) := by
        simpa using hiL
      exact False.elim (by rw [hzero] at hiL'; linarith)
    · have hzero : segmentLength B d (5 : Fin 6) = 0 := by
        norm_num [segmentLength, Fin.ext_iff, hwrap]
      have hiL' : 0 < segmentLength B d (5 : Fin 6) := by
        simpa using hiL
      exact False.elim (by rw [hzero] at hiL'; linarith)
  · fin_cases i
    · exact False.elim (hi0 rfl)
    · change
        0 < incomingStart B d - p.1.1 ∧
          incomingStart B d - p.1.1 < 1 ∧
          0 < -min p.1.2 0 ∧ -min p.1.2 0 < 1
      have htL' : p.1.1 < incomingStart B d := by
        simpa [segmentLength, hwrap] using htL
      exact ⟨by linarith, by linarith, hdepth0, hdepth1⟩
    · change
        0 < -min p.1.2 0 ∧
          -min p.1.2 0 < 1 ∧
          0 < p.1.1 ∧ p.1.1 < 1
      have htL' : p.1.1 < 1 := by
        simpa [segmentLength, hwrap] using htL
      exact ⟨hdepth0, hdepth1, ht0, htL'⟩
    · change
        0 < p.1.1 ∧ p.1.1 < 1 ∧
          0 < 1 + min p.1.2 0 ∧
          1 + min p.1.2 0 < 1
      have htL' : p.1.1 < 1 := by
        simpa [segmentLength, hwrap] using htL
      exact ⟨ht0, htL', hadd0, hadd1⟩
    · change
        0 < 1 + min p.1.2 0 ∧
          1 + min p.1.2 0 < 1 ∧
          0 < 1 - p.1.1 ∧ 1 - p.1.1 < 1
      have htL' : p.1.1 < 1 := by
        simpa [segmentLength, hwrap] using htL
      exact ⟨hadd0, hadd1, by linarith, by linarith⟩
    · change
        0 < 1 - p.1.1 ∧ 1 - p.1.1 < 1 ∧
          0 < -min p.1.2 0 ∧ -min p.1.2 0 < 1
      have htL' : p.1.1 < 1 - successorEnd B d := by
        simpa [segmentLength, hwrap] using htL
      exact ⟨by linarith, by linarith, hdepth0, hdepth1⟩

/-- On the cap half of a square--cap collar, the ordinary triangle
coordinate is a complex translation of the signed seam coordinate. -/
theorem openFaceCoord_capNear_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : 0 < p.1.2) :
    PolygonalPlanarCoordinates.openFaceCoord B f d
        ⟨capNear B f d i p, capNear_open_of_pos B f d i p hp⟩ =
      (-(RibbonBoundaryGeometry.faceStepLength B d) / 2 +
          segmentOffset B d i : ℂ) +
        Complex.equivRealProdCLM.symm p.1 := by
  apply Complex.ext <;>
    simp [PolygonalPlanarCoordinates.openFaceCoord, capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      max_eq_left hp.le] <;>
    ring

/-- On the square half of a square--cap collar, every clockwise boundary
piece has a complex-affine ordinary square coordinate. -/
theorem openUnitSquareCoord_squareNear_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : p.1.2 < 0) :
    PolygonalPlanarCoordinates.openUnitSquareCoord
        ⟨squareNear B f d i p,
          squareNear_open_of_neg B f d i p hp⟩ =
      if (i : Fin 6) = 1 then
        (incomingStart B d : ℂ) -
          Complex.equivRealProdCLM.symm p.1
      else if (i : Fin 6) = 2 then
        Complex.I * Complex.equivRealProdCLM.symm p.1
      else if (i : Fin 6) = 3 then
        Complex.I + Complex.equivRealProdCLM.symm p.1
      else if (i : Fin 6) = 4 then
        (1 + Complex.I) -
          Complex.I * Complex.equivRealProdCLM.symm p.1
      else
        1 - Complex.equivRealProdCLM.symm p.1 := by
  rcases i with ⟨i, hi⟩
  fin_cases i <;>
    apply Complex.ext <;>
    simp [PolygonalPlanarCoordinates.openUnitSquareCoord,
      squareNear, squareNearPoint, Fin.ext_iff,
      min_eq_left hp.le] <;>
    ring

private theorem eq_of_capNear_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {p q : SeamDomain B f d i}
    (hp : 0 ≤ p.1.2) (hq : 0 ≤ q.1.2)
    (h : capNear B f d i p = capNear B f d i q) :
    p = q := by
  apply Subtype.ext
  apply Prod.ext
  · have hx := congrArg (fun z => z.1 0) h
    simpa [capNear, PolygonalPlanarCoordinates.baseNormalPoint] using hx
  · have hy := congrArg (fun z => z.1 1) h
    simpa [capNear, PolygonalPlanarCoordinates.baseNormalPoint,
      max_eq_left hp, max_eq_left hq] using hy

private theorem eq_of_squareNear_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {p q : SeamDomain B f d i}
    (hp : p.1.2 < 0) (hq : q.1.2 < 0)
    (h : squareNear B f d i p = squareNear B f d i q) :
    p = q := by
  have hs :
      squareNearPoint B d i p.1.1 p.1.2 =
        squareNearPoint B d i q.1.1 q.1.2 :=
    congrArg Subtype.val h
  apply Subtype.ext
  rcases i with ⟨i, hi⟩
  fin_cases i <;>
    apply Prod.ext <;>
    simp [squareNearPoint, Fin.ext_iff, min_eq_left hp.le,
      min_eq_left hq.le] at hs <;>
    aesop

private theorem rawCapFixed_injective
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Function.Injective (rawCapTriangle B f d) := by
  intro p q h
  have hs :
      (⟨f, d, p⟩ : CapTriangleCells B) = ⟨f, d, q⟩ :=
    Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
  have h₁ := (Sigma.mk.inj_iff).mp hs
  have hinner :
      (⟨d, p⟩ : Σ d : FaceDart B.rotationSystem f,
        CapMetricGluing.FaceTriangle B f d) =
        ⟨d, q⟩ :=
    eq_of_heq h₁.2
  exact eq_of_heq ((Sigma.mk.inj_iff).mp hinner).2

/-- Away from the finite polygon-vertex saturation, signed square--cap
coordinates are injective in the full equivalence closure. -/
theorem seamMap_injective_of_offExceptional
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {p q : SeamDomain B f d i}
    (hpExc :
      rawCapTriangle B f d (capNear B f d i p) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (hqExc :
      rawCapTriangle B f d (capNear B f d i q) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (h : seamMap B f d i p = seamMap B f d i q) :
    p = q := by
  by_cases hpPos : 0 < p.1.2
  · have hp0 : 0 ≤ p.1.2 := hpPos.le
    have hpOpen := capNear_open_of_pos B f d i p hpPos
    by_cases hq0 : 0 ≤ q.1.2
    · apply eq_of_capNear_eq B f d i hp0 hq0
      apply PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
        B f d hpOpen
      simpa [seamMap, hp0, hq0] using h
    · have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawCapTriangle B f d (capNear B f d i p))
            (rawSquare B
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (squareNear B f d i q)) :=
        Quotient.exact (by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, squareMap, quotientMap] at h; exact h)
      have hraw :=
        PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
          B f d (capNear B f d i p) hpOpen heqv
      simp [rawSquare, rawCapTriangle] at hraw
  · by_cases hpNeg : p.1.2 < 0
    · have hp0 : ¬0 ≤ p.1.2 := by linarith
      have hpOpen := squareNear_open_of_neg B f d i p hpNeg
      by_cases hqNeg : q.1.2 < 0
      · have hq0 : ¬0 ≤ q.1.2 := by linarith
        have hqOpen := squareNear_open_of_neg B f d i q hqNeg
        apply eq_of_squareNear_eq B f d i hpNeg hqNeg
        apply PolygonalSurfaceInteriors.squareMap_injective_on_open
          B _ hpOpen hqOpen
        simpa [seamMap, hp0, hq0] using h
      · have hq0 : 0 ≤ q.1.2 := le_of_not_gt hqNeg
        have heqv :
            Relation.EqvGen (ElementaryGlue B)
              (rawSquare B
                (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
                (squareNear B f d i p))
              (rawCapTriangle B f d (capNear B f d i q)) :=
          Quotient.exact (by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, squareMap, quotientMap] at h; exact h)
        have hraw :=
          PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
            B _ (squareNear B f d i p) hpOpen heqv
        simp [rawSquare, rawCapTriangle] at hraw
    · have hpZero : p.1.2 = 0 := by linarith
      have hp0 : 0 ≤ p.1.2 := hpZero.ge
      by_cases hqPos : 0 < q.1.2
      · have hq0 : 0 ≤ q.1.2 := hqPos.le
        have hqOpen := capNear_open_of_pos B f d i q hqPos
        have hcap :
            capNear B f d i q = capNear B f d i p := by
          apply
            PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
              B f d hqOpen
          simpa [seamMap, hp0, hq0] using h.symm
        exact eq_of_capNear_eq B f d i hp0 hq0 hcap.symm
      · by_cases hqNeg : q.1.2 < 0
        · have hq0 : ¬0 ≤ q.1.2 := by linarith
          have hqOpen := squareNear_open_of_neg B f d i q hqNeg
          have heqv :
              Relation.EqvGen (ElementaryGlue B)
                (rawSquare B
                  (G.dartVertex
                    (FaceCycles.facePerm B.rotationSystem d))
                  (squareNear B f d i q))
                (rawCapTriangle B f d (capNear B f d i p)) :=
            Quotient.exact (by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, squareMap, quotientMap] at h; exact h.symm)
          have hraw :=
            PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
              B _ (squareNear B f d i q) hqOpen heqv
          simp [rawSquare, rawCapTriangle] at hraw
        · have hqZero : q.1.2 = 0 := by linarith
          have hq0 : 0 ≤ q.1.2 := hqZero.ge
          have hquot :
              quotientMap B
                  (rawCapTriangle B f d (capNear B f d i p)) =
                quotientMap B
                  (rawCapTriangle B f d (capNear B f d i q)) := by
            simpa [seamMap, hp0, hq0, capTriangleMap] using h
          have heqv :
              Relation.EqvGen (ElementaryGlue B)
                (rawCapTriangle B f d (capNear B f d i p))
                (rawCapTriangle B f d (capNear B f d i q)) :=
            Quotient.exact hquot
          rcases
              PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
                B heqv hpExc with heq | hstep
          · have hcap : capNear B f d i p = capNear B f d i q :=
              rawCapFixed_injective B f d heq
            exact eq_of_capNear_eq B f d i hp0 hq0 hcap
          · let tp : SegmentParam B d i :=
              ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
            have hcp :=
              capNear_eq_capBaseSegment B f d i p hpZero
            let j : PolygonalGlueClosed.GlueIndex B :=
              Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))
            have ht :
                PolygonalGlueClosed.IsInteriorParam
                  (j := j) tp := by
              simpa [j, tp, PolygonalGlueClosed.IsInteriorParam,
                PolygonalGlueClosed.glueLength] using
                And.intro p.2.1 p.2.2.1
            have hs :
                rawCapTriangle B f d (capNear B f d i p) =
                  PolygonalGlueClosed.glueSide B j true tp := by
              rw [hcp]
              rfl
            have hpartner :=
              PolygonalGlueBounded.eq_partner_of_symmStep_glueSide
                B j tp true ht (hs ▸ hpExc) (hs ▸ hstep)
            have hkind := congrArg
              (fun x : RawCell B =>
                match x with
                | Sum.inl _ => (0 : Fin 4)
                | Sum.inr (Sum.inl _) => 1
                | Sum.inr (Sum.inr (Sum.inl _)) => 2
                | Sum.inr (Sum.inr (Sum.inr _)) => 3)
              hpartner
            norm_num [j, PolygonalGlueClosed.glueSide,
              PolygonalGlueClosed.glueLeft,
              PolygonalGlueClosed.glueRight,
              rawSquare, rawCapTriangle] at hkind
            omega

/-- Signed square--cap collar with the finite cone-point saturation
removed. -/
abbrev OffExceptionalDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :=
  {p : SeamDomain B f d i //
    rawCapTriangle B f d (capNear B f d i p) ∉
      PolygonalGlueBounded.glueExceptionalSet B}

private theorem continuous_rawCapNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Continuous (fun p : SeamDomain B f d i =>
      rawCapTriangle B f d (capNear B f d i p)) := by
  exact continuous_inr.comp
    (continuous_inr.comp
      (continuous_inl.comp
        (continuous_sigmaMk.comp
          (continuous_sigmaMk.comp
            (continuous_capNear B f d i)))))

theorem isOpen_offExceptional
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    IsOpen
      {p : SeamDomain B f d i |
        rawCapTriangle B f d (capNear B f d i p) ∉
          PolygonalGlueBounded.glueExceptionalSet B} := by
  exact
    ((PolygonalGlueBounded.glueExceptionalSet_finite B).isClosed.preimage
      (continuous_rawCapNear B f d i)).isOpen_compl

/-- Restriction of the seam map to its non-cone part. -/
noncomputable def offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    OffExceptionalDomain B f d i → PolygonalSurface B :=
  fun p => seamMap B f d i p.1

theorem continuous_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Continuous (offExceptionalMap B f d i) :=
  (continuous_seamMap B f d i).comp continuous_subtype_val

theorem injective_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Function.Injective (offExceptionalMap B f d i) := by
  intro p q h
  exact Subtype.ext
    (seamMap_injective_of_offExceptional
      B f d i p.2 q.2 h)

/-- Standard complex signed coordinates on a square--cap seam. -/
noncomputable def offExceptionalCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    OffExceptionalDomain B f d i → ℂ :=
  fun p => Complex.equivRealProdCLM.symm p.1.1

theorem offExceptionalCoord_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Topology.IsOpenEmbedding (offExceptionalCoord B f d i) := by
  have h₁ :
      Topology.IsOpenEmbedding
        (Subtype.val :
          OffExceptionalDomain B f d i → SeamDomain B f d i) :=
    (isOpen_offExceptional B f d i).isOpenEmbedding_subtypeVal
  have h₂ :
      Topology.IsOpenEmbedding
        (Subtype.val : SeamDomain B f d i → ℝ × ℝ) :=
    (isOpen_seamDomain B f d i).isOpenEmbedding_subtypeVal
  exact
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
      (h₂.comp h₁)

noncomputable def offExceptionalReal
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    OffExceptionalDomain B f d i → ℝ × ℝ :=
  fun p => p.1.1

theorem offExceptionalReal_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Topology.IsOpenEmbedding (offExceptionalReal B f d i) := by
  have h₁ :
      Topology.IsOpenEmbedding
        (Subtype.val :
          OffExceptionalDomain B f d i → SeamDomain B f d i) :=
    (isOpen_offExceptional B f d i).isOpenEmbedding_subtypeVal
  have h₂ :
      Topology.IsOpenEmbedding
        (Subtype.val : SeamDomain B f d i → ℝ × ℝ) :=
    (isOpen_seamDomain B f d i).isOpenEmbedding_subtypeVal
  exact h₂.comp h₁

def realImage
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (s : Set (OffExceptionalDomain B f d i)) : Set (ℝ × ℝ) :=
  offExceptionalReal B f d i '' s

theorem isOpen_realImage
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)} (hs : IsOpen s) :
    IsOpen (realImage B f d i s) :=
  (offExceptionalReal_isOpenEmbedding B f d i).isOpenMap s hs

/-- Signed normal coordinate read from the closed cap triangle. -/
noncomputable def capSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (q : CapMetricGluing.FaceTriangle B f d) : ℝ × ℝ :=
  (q.1 0 + RibbonBoundaryGeometry.faceStepLength B d / 2 -
      segmentOffset B d i,
    q.1 1)

theorem continuous_capSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Continuous (capSignedCoord B f d i) := by
  unfold capSignedCoord
  fun_prop

def capCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (s : Set (OffExceptionalDomain B f d i)) :
    Set (CapMetricGluing.FaceTriangle B f d) :=
  {q | capSignedCoord B f d i q ∈ realImage B f d i s}

theorem isOpen_capCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)} (hs : IsOpen s) :
    IsOpen (capCollarSet B f d i s) :=
  (isOpen_realImage B f d i hs).preimage
    (continuous_capSignedCoord B f d i)

/-- Signed collar coordinate read from the paired closed square. -/
noncomputable def squareSignedCoord
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (q : RibbonBandGluing.UnitSquareCell) : ℝ × ℝ :=
  if i = 1 then
    (incomingStart B d - q.1.1, -q.1.2)
  else if i = 2 then
    (q.1.2, -q.1.1)
  else if i = 3 then
    (q.1.1, q.1.2 - 1)
  else if i = 4 then
    (1 - q.1.2, q.1.1 - 1)
  else
    (1 - q.1.1, -q.1.2)

theorem continuous_squareSignedCoord
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    Continuous (squareSignedCoord B d i) := by
  unfold squareSignedCoord
  split_ifs <;> fun_prop

def squareCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (s : Set (OffExceptionalDomain B f d i)) :
    Set RibbonBandGluing.UnitSquareCell :=
  {q | squareSignedCoord B d i q ∈ realImage B f d i s}

theorem isOpen_squareCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)} (hs : IsOpen s) :
    IsOpen (squareCollarSet B f d i s) :=
  (isOpen_realImage B f d i hs).preimage
    (continuous_squareSignedCoord B d i)

private theorem rawCapFixed_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (rawCapTriangle B f d) := by
  exact Topology.IsOpenEmbedding.inr.comp
    (Topology.IsOpenEmbedding.inr.comp
      (Topology.IsOpenEmbedding.inl.comp
        (Topology.IsOpenEmbedding.sigmaMk.comp
          Topology.IsOpenEmbedding.sigmaMk)))

private theorem rawSquareFixed_isOpenEmbedding
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Topology.IsOpenEmbedding (rawSquare B v) :=
  Topology.IsOpenEmbedding.inl.comp
    Topology.IsOpenEmbedding.sigmaMk

def rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (s : Set (OffExceptionalDomain B f d i)) : Set (RawCell B) :=
  rawCapTriangle B f d '' capCollarSet B f d i s ∪
    rawSquare B
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem d)) ''
        squareCollarSet B f d i s

theorem isOpen_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)} (hs : IsOpen s) :
    IsOpen (rawSeamSet B f d i s) := by
  exact
    ((rawCapFixed_isOpenEmbedding B f d).isOpenMap
      _ (isOpen_capCollarSet B f d i hs)).union
    ((rawSquareFixed_isOpenEmbedding B
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))).isOpenMap
        _ (isOpen_squareCollarSet B f d i hs))

theorem capNear_mem_capCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)}
    (p : OffExceptionalDomain B f d i) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2) :
    capNear B f d i p.1 ∈ capCollarSet B f d i s := by
  change capSignedCoord B f d i (capNear B f d i p.1) ∈
    offExceptionalReal B f d i '' s
  refine ⟨p, hp, ?_⟩
  apply Prod.ext
  · simp [capSignedCoord, capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      offExceptionalReal]
    ring
  · simp [capSignedCoord, capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      offExceptionalReal, max_eq_left hdepth]

theorem squareNear_mem_squareCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)}
    (p : OffExceptionalDomain B f d i) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0) :
    squareNear B f d i p.1 ∈ squareCollarSet B f d i s := by
  change squareSignedCoord B d i (squareNear B f d i p.1) ∈
    offExceptionalReal B f d i '' s
  refine ⟨p, hp, ?_⟩
  rcases i with ⟨i, hi⟩
  fin_cases i <;>
    apply Prod.ext <;>
    simp [squareSignedCoord, squareNear, squareNearPoint,
      offExceptionalReal, Fin.ext_iff, min_eq_left hdepth] <;>
    ring

theorem mem_capCollarSet_iff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)}
    (q : CapMetricGluing.FaceTriangle B f d) :
    q ∈ capCollarSet B f d i s ↔
      ∃ p : OffExceptionalDomain B f d i,
        p ∈ s ∧ 0 ≤ p.1.1.2 ∧ capNear B f d i p.1 = q := by
  constructor
  · rintro ⟨p, hp, hcoord⟩
    have hx := congrArg Prod.fst hcoord
    have hy := congrArg Prod.snd hcoord
    simp only [offExceptionalReal] at hx hy
    have hdepth : 0 ≤ p.1.1.2 := by
      rw [hy]
      exact
        PolygonalPlanarCoordinates.faceTriangle_apply_one_nonneg
          B f d q
    refine ⟨p, hp, hdepth, ?_⟩
    apply Subtype.ext
    ext k
    fin_cases k
    · change
        -RibbonBoundaryGeometry.faceStepLength B d / 2 +
            (segmentOffset B d i + p.1.1.1) = q.1 0
      change p.1.1.1 =
        q.1 0 + RibbonBoundaryGeometry.faceStepLength B d / 2 -
          segmentOffset B d i at hx
      linarith
    · change max p.1.1.2 0 = q.1 1
      rw [max_eq_left hdepth]
      exact hy
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact capNear_mem_capCollarSet B f d i p hp hdepth

theorem mem_squareCollarSet_iff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)}
    (q : RibbonBandGluing.UnitSquareCell) :
    q ∈ squareCollarSet B f d i s ↔
      ∃ p : OffExceptionalDomain B f d i,
        p ∈ s ∧ p.1.1.2 ≤ 0 ∧ squareNear B f d i p.1 = q := by
  constructor
  · rintro ⟨p, hp, hcoord⟩
    have hx := congrArg Prod.fst hcoord
    have hy := congrArg Prod.snd hcoord
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact False.elim (hi.1 rfl)
    · simp [offExceptionalReal, squareSignedCoord,
        Fin.ext_iff] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by linarith [q.2.2.2.1]
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change incomingStart B d - p.1.1.1 = q.1.1
        linarith
      · change -min p.1.1.2 0 = q.1.2
        rw [min_eq_left hdepth]
        linarith
    · simp [offExceptionalReal, squareSignedCoord,
        Fin.ext_iff] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by linarith [q.2.1]
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change -min p.1.1.2 0 = q.1.1
        rw [min_eq_left hdepth]
        linarith
      · exact hx
    · simp [offExceptionalReal, squareSignedCoord,
        Fin.ext_iff] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by linarith [q.2.2.2.2]
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · change 1 + min p.1.1.2 0 = q.1.2
        rw [min_eq_left hdepth]
        linarith
    · simp [offExceptionalReal, squareSignedCoord,
        Fin.ext_iff] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by linarith [q.2.2.1]
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change 1 + min p.1.1.2 0 = q.1.1
        rw [min_eq_left hdepth]
        linarith
      · change 1 - p.1.1.1 = q.1.2
        linarith
    · simp [offExceptionalReal, squareSignedCoord,
        Fin.ext_iff] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by linarith [q.2.2.2.1]
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change 1 - p.1.1.1 = q.1.1
        linarith
      · change -min p.1.1.2 0 = q.1.2
        rw [min_eq_left hdepth]
        linarith
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact squareNear_mem_squareCollarSet B f d i p hp hdepth

theorem zero_raw_representatives
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (p : SeamDomain B f d i) (hp : p.1.2 = 0) :
    ∃ t : PolygonalGlueClosed.GlueParam B
        (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))),
      PolygonalGlueClosed.IsInteriorParam t ∧
      rawSquare B
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (squareNear B f d i p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) false t ∧
      rawCapTriangle B f d (capNear B f d i p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) true t := by
  let t : SegmentParam B d i :=
    ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [PolygonalGlueClosed.IsInteriorParam,
      PolygonalGlueClosed.glueLength] using
      And.intro p.2.1 p.2.2.1
  · rw [squareNear_eq_squareBoundary B f d i p hp]
    rfl
  · rw [capNear_eq_capBaseSegment B f d i p hp]
    rfl

private theorem eqvGen_from_cap_mem_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)}
    (p : OffExceptionalDomain B f d i) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f d (capNear B f d i p.1)) x) :
    x ∈ rawSeamSet B f d i s := by
  by_cases hpos : 0 < p.1.1.2
  · have hopen := capNear_open_of_pos B f d i p.1 hpos
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
        B f d (capNear B f d i p.1) hopen heq
    rw [hx]
    exact Or.inl
      ⟨capNear B f d i p.1,
        capNear_mem_capCollarSet B f d i p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, ht, hsquare, hcap⟩ :=
      zero_raw_representatives B f d i p.1 hzero
    rcases
        PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
          B heq p.2 with hx | hx
    · rw [← hx]
      exact Or.inl
        ⟨capNear B f d i p.1,
          capNear_mem_capCollarSet B f d i p hp hdepth, rfl⟩
    · have hpartner :=
        PolygonalGlueBounded.eq_partner_of_symmStep_glueSide
          B (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))
          t true ht (hcap ▸ p.2) (hcap ▸ hx)
      have hxs :
          x = rawSquare B
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (squareNear B f d i p.1) := by
        calc
          x = PolygonalGlueClosed.glueSide B
              (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))
              (!true) t := hpartner
          _ = PolygonalGlueClosed.glueSide B
              (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))
              false t := by simp
          _ = rawSquare B
              (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
              (squareNear B f d i p.1) := hsquare.symm
      rw [hxs]
      exact Or.inr
        ⟨squareNear B f d i p.1,
          squareNear_mem_squareCollarSet B f d i p hp hzero.le, rfl⟩

private theorem eqvGen_from_square_mem_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {s : Set (OffExceptionalDomain B f d i)}
    (p : OffExceptionalDomain B f d i) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawSquare B
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (squareNear B f d i p.1)) x) :
    x ∈ rawSeamSet B f d i s := by
  by_cases hneg : p.1.1.2 < 0
  · have hopen := squareNear_open_of_neg B f d i p.1 hneg
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
        B _ (squareNear B f d i p.1) hopen heq
    rw [hx]
    exact Or.inr
      ⟨squareNear B f d i p.1,
        squareNear_mem_squareCollarSet B f d i p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, _ht, hsquare, hcap⟩ :=
      zero_raw_representatives B f d i p.1 hzero
    have hglue :
        Relation.EqvGen (ElementaryGlue B)
          (rawCapTriangle B f d (capNear B f d i p.1))
          (rawSquare B
            (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
            (squareNear B f d i p.1)) := by
      rw [hcap, hsquare]
      exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _
          ((PolygonalGlueClosed.elementaryGlue_iff_exists_index B).mpr
            ⟨Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)),
              t, rfl, rfl⟩))
    apply eqvGen_from_cap_mem_rawSeamSet
      B f d i p hp hzero.ge
    exact Relation.EqvGen.trans _ _ _ hglue heq

theorem quotient_preimage_image_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (s : Set (OffExceptionalDomain B f d i)) :
    quotientMap B ⁻¹' (quotientMap B '' rawSeamSet B f d i s) =
      rawSeamSet B f d i s := by
  ext x
  constructor
  · rintro ⟨r, hr, hquot⟩
    have heq :
        Relation.EqvGen (ElementaryGlue B) r x :=
      Quotient.exact hquot
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_capCollarSet_iff B f d i q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_cap_mem_rawSeamSet
        B f d i p hp hdepth heq
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_squareCollarSet_iff B f d i q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_square_mem_rawSeamSet
        B f d i p hp hdepth heq
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem image_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (s : Set (OffExceptionalDomain B f d i)) :
    offExceptionalMap B f d i '' s =
      quotientMap B '' rawSeamSet B f d i s := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_cases hdepth : 0 ≤ p.1.1.2
    · refine
        ⟨rawCapTriangle B f d (capNear B f d i p.1), ?_, ?_⟩
      · exact Or.inl
          ⟨capNear B f d i p.1,
            capNear_mem_capCollarSet B f d i p hp hdepth, rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, capTriangleMap]
    · refine
        ⟨rawSquare B
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (squareNear B f d i p.1), ?_, ?_⟩
      · exact Or.inr
          ⟨squareNear B f d i p.1,
            squareNear_mem_squareCollarSet B f d i p hp
              (le_of_lt (lt_of_not_ge hdepth)), rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, squareMap]
  · rintro ⟨r, hr, rfl⟩
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_capCollarSet_iff B f d i q).mp hq
      refine ⟨p, hp, ?_⟩
      simp [offExceptionalMap, seamMap, hdepth, capTriangleMap, hpq]
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_squareCollarSet_iff B f d i q).mp hq
      refine ⟨p, hp, ?_⟩
      by_cases hneg : p.1.1.2 < 0
      · have hnge : ¬0 ≤ p.1.1.2 := by linarith
        simp [offExceptionalMap, seamMap, hnge, squareMap, hpq]
      · have hzero : p.1.1.2 = 0 := by linarith
        rw [show offExceptionalMap B f d i p =
            capTriangleMap B f d (capNear B f d i p.1) by
          simp [offExceptionalMap, seamMap, hzero]]
        rw [← hpq]
        exact
          (quotient_squareNear_eq_capNear B f d i p.1 hzero).symm

theorem offExceptionalMap_isOpenMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    IsOpenMap (offExceptionalMap B f d i) := by
  intro s hs
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen
    (quotientMap B ⁻¹' (offExceptionalMap B f d i '' s))
  rw [image_offExceptionalMap B f d i s,
    quotient_preimage_image_rawSeamSet B f d i s]
  exact isOpen_rawSeamSet B f d i hs

/-- The non-cone square--cap seam parameterization is a genuine open
embedding into the polygonal quotient. -/
theorem offExceptionalMap_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Topology.IsOpenEmbedding (offExceptionalMap B f d i) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_offExceptionalMap B f d i)
    (injective_offExceptionalMap B f d i)
    (offExceptionalMap_isOpenMap B f d i)

private theorem openCap_not_exceptional
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f d)
    (hq : PolygonalSurfaceInteriors.InOpenFaceTriangle B f d q) :
    rawCapTriangle B f d q ∉
      PolygonalGlueBounded.glueExceptionalSet B := by
  have hnotSide :
      ∀ (j : PolygonalGlueClosed.GlueIndex B)
        (t : PolygonalGlueClosed.GlueParam B j)
        (right : Bool),
        rawCapTriangle B f d q ≠
          PolygonalGlueClosed.glueSide B j right t := by
    intro j t right heq
    have hglue :
        ElementaryGlue B
          (PolygonalGlueClosed.glueLeft B j t)
          (PolygonalGlueClosed.glueRight B j t) :=
      (PolygonalGlueClosed.elementaryGlue_iff_exists_index B).mpr
        ⟨j, t, rfl, rfl⟩
    have hn :=
      PolygonalSurfaceInteriors.elementary_not_incident_openCapTriangle
        B f d q hq hglue
    cases right
    · exact hn.1 (by
        simpa [PolygonalGlueClosed.glueSide] using heq.symm)
    · exact hn.2 (by
        simpa [PolygonalGlueClosed.glueSide] using heq.symm)
  intro hex
  rcases hex with hex | hex
  · obtain ⟨⟨j, right, terminal⟩, heq⟩ := hex
    exact hnotSide j
      (PolygonalGlueClosed.glueEndpointParam B j terminal)
      right heq.symm
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hex
    obtain ⟨right, hright⟩ := Set.mem_iUnion.mp hj
    obtain ⟨t, _ht, heq⟩ := hright
    exact hnotSide j t (!right) heq.symm

/-- Every positive square--cap side has a positive-depth nonexceptional
point. -/
noncomputable instance offExceptionalDomainNonempty
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Nonempty (OffExceptionalDomain B f d i) := by
  let S := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) S
  let L := segmentLength B d i
  let o := segmentOffset B d i
  let u := o + L / 2
  let m := min u (S - u)
  have hS : 0 < S :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos
      (RibbonBoundaryGeometry.capRadius_pos B f) hS.le
      (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d)
  have hL : 0 < L := i.property.2
  have ho : 0 ≤ o := segmentOffset_nonneg B d i
  have hoL : o + L ≤ S :=
    segmentOffset_add_length_le B d i
  have hu0 : 0 < u := by
    dsimp only [u]
    nlinarith
  have huS : u < S := by
    dsimp only [u]
    nlinarith
  have hm0 : 0 < m := by
    exact lt_min hu0 (sub_pos.mpr huS)
  have hmu : m ≤ u := min_le_left _ _
  have hmSu : m ≤ S - u := min_le_right _ _
  let y := H * m / S
  have hy0 : 0 < y := by
    exact div_pos (mul_pos hH hm0) hS
  have hhalf :
      (S / 2) * y = H * m / 2 := by
    dsimp only [y]
    field_simp [ne_of_gt hS]
  let p : ℝ × ℝ := (L / 2, y)
  have hp :
      p ∈ {z : ℝ × ℝ |
        0 < z.1 ∧ z.1 < L ∧ -1 < z.2 ∧
          0 < H * (o + z.1) - (S / 2) * z.2 ∧
          0 < H * (S - (o + z.1)) - (S / 2) * z.2} := by
    dsimp only [p]
    have hu : o + L / 2 = u := rfl
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · linarith
    constructor
    · rw [hu, hhalf]
      nlinarith [mul_le_mul_of_nonneg_left hmu hH.le,
        mul_pos hH hm0]
    · rw [hu, hhalf]
      nlinarith [mul_le_mul_of_nonneg_left hmSu hH.le,
        mul_pos hH hm0]
  let ps : SeamDomain B f d i := ⟨p, hp⟩
  have hopen :
      PolygonalSurfaceInteriors.InOpenFaceTriangle B f d
        (capNear B f d i ps) := by
    apply capNear_open_of_pos
    exact hy0
  exact ⟨⟨ps,
    openCap_not_exceptional B f d (capNear B f d i ps) hopen⟩⟩

/-- Every strict-interior square--cap gluing point outside the finite
exceptional set lies in the range of the signed seam chart. -/
theorem quotient_glueSide_mem_range_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (t : PolygonalGlueClosed.GlueParam B
      (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))))
    (ht : PolygonalGlueClosed.IsInteriorParam t)
    (hnot :
      PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) true t ∉
        PolygonalGlueBounded.glueExceptionalSet B) :
    quotientMap B
        (PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) true t) ∈
      Set.range (offExceptionalMap B f d i) := by
  have ht' :
      0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i := by
    simpa [PolygonalGlueClosed.IsInteriorParam,
      PolygonalGlueClosed.glueLength] using ht
  have hH :=
    IsoscelesCapTriangle.height_pos
      (RibbonBoundaryGeometry.capRadius_pos B f)
      (RibbonBoundaryGeometry.faceStepLength_pos B d).le
      (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d)
  have hoff := segmentOffset_nonneg B d i
  have hend := segmentOffset_add_length_le B d i
  let p : SeamDomain B f d i :=
    ⟨((t : ℝ), 0), ht'.1, ht'.2, by norm_num, by
      have hu : 0 <
          segmentOffset B d i + (t : ℝ) := by linarith
      nlinarith [mul_pos hH hu], by
      have hu : 0 <
          RibbonBoundaryGeometry.faceStepLength B d -
            (segmentOffset B d i + (t : ℝ)) := by
        linarith
      nlinarith [mul_pos hH hu]⟩
  have hraw :
      rawCapTriangle B f d (capNear B f d i p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) true t := by
    rw [capNear_eq_capBaseSegment B f d i p (by rfl)]
    rfl
  let q : OffExceptionalDomain B f d i := ⟨p, hraw ▸ hnot⟩
  refine ⟨q, ?_⟩
  change seamMap B f d i p =
    quotientMap B
      (PolygonalGlueClosed.glueSide B
        (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) true t)
  rw [← hraw]
  simp [seamMap, capTriangleMap, p]

end PolygonalSquareCapSeam
end SdpBounds
