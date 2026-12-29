import SdpBounds.Proofs.PolygonalGlueBounded
import SdpBounds.Proofs.PolygonalPlanarCoordinates
import Mathlib.Topology.Piecewise

/-!
# Literal Euclidean charts across band--cap seams

For the zeroth marked interval on a cap-triangle base, the paired ribbon
side is a long side of an edge band.  This file uses arclength along that
interval and signed Euclidean normal depth to construct the corresponding
non-cone seam parameterization.
-/

namespace SdpBounds
namespace PolygonalBandCapSeam

open Multigraph
open PolygonalSurfaceQuotient
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

/-- Open signed normal-coordinate domain across a band--cap seam.  Positive
depth lies in the cap, negative depth in the band.  The last two strict
inequalities are precisely the two sloping-side inequalities of the cap
triangle. -/
abbrev SeamDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  {p : ℝ × ℝ //
    0 < p.1 ∧ p.1 < 1 ∧
      -B.width (d : G.Dart).1 < p.2 ∧
      0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) * p.1 -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2 ∧
      0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
              (RibbonBoundaryGeometry.faceStepLength B d - p.1) -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2}

theorem isOpen_seamDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    IsOpen
      {p : ℝ × ℝ |
        0 < p.1 ∧ p.1 < 1 ∧
          -B.width (d : G.Dart).1 < p.2 ∧
          0 <
            IsoscelesCapTriangle.height
                (RibbonBoundaryGeometry.capRadius B f)
                (RibbonBoundaryGeometry.faceStepLength B d) * p.1 -
              (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2 ∧
          0 <
            IsoscelesCapTriangle.height
                (RibbonBoundaryGeometry.capRadius B f)
                (RibbonBoundaryGeometry.faceStepLength B d) *
                (RibbonBoundaryGeometry.faceStepLength B d - p.1) -
              (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2} := by
  have h₁ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {p : ℝ × ℝ | p.1 < (1 : ℝ)} :=
    isOpen_lt continuous_fst continuous_const
  have h₃ :
      IsOpen {p : ℝ × ℝ |
        -B.width (d : G.Dart).1 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have h₄ :
      IsOpen {p : ℝ × ℝ |
        (0 : ℝ) <
          IsoscelesCapTriangle.height
              (RibbonBoundaryGeometry.capRadius B f)
              (RibbonBoundaryGeometry.faceStepLength B d) * p.1 -
            (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h₅ :
      IsOpen {p : ℝ × ℝ |
        (0 : ℝ) <
          IsoscelesCapTriangle.height
              (RibbonBoundaryGeometry.capRadius B f)
              (RibbonBoundaryGeometry.faceStepLength B d) *
                (RibbonBoundaryGeometry.faceStepLength B d - p.1) -
            (RibbonBoundaryGeometry.faceStepLength B d / 2) * p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  simpa only [Set.setOf_and] using
    h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))

private theorem faceStepLength_one_le
    (B : RibbonBlueprint G) (d : G.Dart) :
    1 ≤ RibbonBoundaryGeometry.faceStepLength B d := by
  unfold RibbonBoundaryGeometry.faceStepLength
  linarith [RibbonBoundaryGeometry.squareArcLength_nonneg B d]

private theorem capNear_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) :
    PolygonalPlanarCoordinates.baseNormalPoint
        B d p.1.1 (max p.1.2 0) ∈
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
      have hS := faceStepLength_one_le B (d : G.Dart)
      nlinarith [p.2.2.1]

/-- Cap representative, with negative depth clamped to the common base. -/
noncomputable def capNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    SeamDomain B f d → CapMetricGluing.FaceTriangle B f d :=
  fun p =>
    ⟨PolygonalPlanarCoordinates.baseNormalPoint
        B d p.1.1 (max p.1.2 0),
      capNear_mem B f d p⟩

theorem continuous_capNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (capNear B f d) := by
  apply Continuous.subtype_mk
  unfold PolygonalPlanarCoordinates.baseNormalPoint
  fun_prop

private theorem bandNear_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) :
    RibbonBandGluing.InBandRectangle B (d : G.Dart).1
      (if (d : G.Dart).2 = false then
        (p.1.1, B.width (d : G.Dart).1 + min p.1.2 0)
      else
        (1 - p.1.1, -min p.1.2 0)) := by
  have ht0 : 0 ≤ p.1.1 := p.2.1.le
  have ht1 : p.1.1 ≤ 1 := p.2.2.1.le
  have hsW : -B.width (d : G.Dart).1 < p.1.2 :=
    p.2.2.2.1
  have hmin0 : min p.1.2 0 ≤ 0 := min_le_right _ _
  have hminW : -B.width (d : G.Dart).1 < min p.1.2 0 :=
    lt_min hsW (by
      have := B.width_pos (d : G.Dart).1
      linarith)
  unfold RibbonBandGluing.InBandRectangle
  split_ifs
  · exact ⟨ht0, ht1, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Band representative, with positive depth clamped to the common long
side. -/
noncomputable def bandNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    SeamDomain B f d →
      RibbonBandGluing.BandRectangleCell B (d : G.Dart).1 :=
  fun p =>
    ⟨if (d : G.Dart).2 = false then
        (p.1.1, B.width (d : G.Dart).1 + min p.1.2 0)
      else
        (1 - p.1.1, -min p.1.2 0),
      bandNear_mem B f d p⟩

theorem continuous_bandNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (bandNear B f d) := by
  rcases d with ⟨d, hd⟩
  rcases d with ⟨e, b⟩
  cases b
  · apply Continuous.subtype_mk
    simp only [bandNear, Bool.false_eq, if_pos]
    fun_prop
  · apply Continuous.subtype_mk
    simp only [bandNear, Bool.true_eq_false, if_false]
    fun_prop

private theorem capNear_eq_capBaseSegment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    capNear B f d p =
      capBaseSegment B f d 0
        ⟨p.1.1, p.2.1.le, by
          simpa [segmentLength] using p.2.2.1.le⟩ := by
  apply Subtype.ext
  have hs :
      RibbonBoundaryGeometry.faceStepLength B d ≠ 0 :=
    ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B d)
  ext i
  fin_cases i
  · simp [capNear, PolygonalPlanarCoordinates.baseNormalPoint,
      capBaseSegment, AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      segmentOffset, hp]
    field_simp [hs]
    ring
  · simp [capNear, PolygonalPlanarCoordinates.baseNormalPoint,
      capBaseSegment, AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase, hp]

private theorem bandNear_eq_bandLongBoundary
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    bandNear B f d p =
      bandLongBoundary B d
        ⟨p.1.1, p.2.1.le, by
          simpa [segmentLength] using p.2.2.1.le⟩ := by
  apply Subtype.ext
  by_cases hd : (d : G.Dart).2 = false
  · simp [bandNear, bandLongBoundary, bandLongBoundaryPoint,
      hp, hd]
  · simp [bandNear, bandLongBoundary, bandLongBoundaryPoint,
      hp, hd]

theorem quotient_bandNear_eq_capNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    bandMap B (d : G.Dart).1 (bandNear B f d p) =
      capTriangleMap B f d (capNear B f d p) := by
  let t : SegmentParam B d 0 :=
    ⟨p.1.1, p.2.1.le, by
      simpa [segmentLength] using p.2.2.1.le⟩
  rw [bandNear_eq_bandLongBoundary B f d p hp,
    capNear_eq_capBaseSegment B f d p hp]
  exact band_cap_eq B f d t

/-- The map from signed normal coordinates to the polygonal quotient. -/
noncomputable def seamMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    SeamDomain B f d → PolygonalSurface B :=
  fun p =>
    if 0 ≤ p.1.2 then
      capTriangleMap B f d (capNear B f d p)
    else
      bandMap B (d : G.Dart).1 (bandNear B f d p)

theorem continuous_seamMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (seamMap B f d) := by
  unfold seamMap
  apply Continuous.if_le
  · exact (continuous_capTriangleMap B f d).comp
      (continuous_capNear B f d)
  · exact (continuous_bandMap B (d : G.Dart).1).comp
      (continuous_bandNear B f d)
  · exact continuous_const
  · fun_prop
  · intro p hp
    exact (quotient_bandNear_eq_capNear B f d p hp.symm).symm

theorem capNear_open_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : 0 < p.1.2) :
    PolygonalSurfaceInteriors.InOpenFaceTriangle B f d
      (capNear B f d p) := by
  have hopen :=
    PolygonalPlanarCoordinates.baseNormalPoint_inOpenFacePlane
      B f d p.1.1 p.1.2 hp p.2.2.2.2.1 p.2.2.2.2.2
  simpa [capNear, max_eq_left hp.le,
    PolygonalSurfaceInteriors.InOpenFaceTriangle,
    PolygonalPlanarCoordinates.InOpenFacePlane] using hopen

theorem bandNear_open_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 < 0) :
    PolygonalSurfaceInteriors.InOpenBandRectangle B (d : G.Dart).1
      (bandNear B f d p) := by
  have ht0 := p.2.1
  have ht1 := p.2.2.1
  have hsW := p.2.2.2.1
  rcases d with ⟨⟨e, b⟩, hd⟩
  cases b
  · change
      0 < p.1.1 ∧ p.1.1 < 1 ∧
        0 < B.width e + min p.1.2 0 ∧
        B.width e + min p.1.2 0 < B.width e
    rw [min_eq_left hp.le]
    exact ⟨ht0, ht1, by linarith, by linarith⟩
  · change
      0 < 1 - p.1.1 ∧ 1 - p.1.1 < 1 ∧
        0 < -min p.1.2 0 ∧ -min p.1.2 0 < B.width e
    rw [min_eq_left hp.le]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- On the cap half of a band--cap collar, the ordinary triangle
coordinate is a complex translation of the signed seam coordinate. -/
theorem openFaceCoord_capNear_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : 0 < p.1.2) :
    PolygonalPlanarCoordinates.openFaceCoord B f d
        ⟨capNear B f d p, capNear_open_of_pos B f d p hp⟩ =
      (-(RibbonBoundaryGeometry.faceStepLength B d) / 2 : ℂ) +
        Complex.equivRealProdCLM.symm p.1 := by
  apply Complex.ext <;>
    simp [PolygonalPlanarCoordinates.openFaceCoord, capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      max_eq_left hp.le]

/-- On the band half of a band--cap collar, the ordinary rectangle
coordinate is complex-affine in the signed seam coordinate. -/
theorem openBandCoord_bandNear_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 < 0) :
    PolygonalPlanarCoordinates.openBandCoord B (d : G.Dart).1
        ⟨bandNear B f d p, bandNear_open_of_neg B f d p hp⟩ =
      if (d : G.Dart).2 = false then
        Complex.equivRealProdCLM.symm p.1 +
          Complex.I * B.width (d : G.Dart).1
      else
        1 - Complex.equivRealProdCLM.symm p.1 := by
  rcases d with ⟨⟨e, b⟩, hd⟩
  cases b
  · apply Complex.ext <;>
      simp [PolygonalPlanarCoordinates.openBandCoord, bandNear,
        min_eq_left hp.le] <;>
      ring
  · apply Complex.ext <;>
      simp [PolygonalPlanarCoordinates.openBandCoord, bandNear,
        min_eq_left hp.le] <;>
      ring

private theorem eq_of_capNear_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {p q : SeamDomain B f d}
    (hp : 0 ≤ p.1.2) (hq : 0 ≤ q.1.2)
    (h : capNear B f d p = capNear B f d q) :
    p = q := by
  apply Subtype.ext
  apply Prod.ext
  · have hx := congrArg (fun z => z.1 0) h
    simpa [capNear, PolygonalPlanarCoordinates.baseNormalPoint] using hx
  · have hy := congrArg (fun z => z.1 1) h
    simpa [capNear, PolygonalPlanarCoordinates.baseNormalPoint,
      max_eq_left hp, max_eq_left hq] using hy

private theorem eq_of_bandNear_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {p q : SeamDomain B f d}
    (hp : p.1.2 < 0) (hq : q.1.2 < 0)
    (h : bandNear B f d p = bandNear B f d q) :
    p = q := by
  apply Subtype.ext
  rcases d with ⟨⟨e, b⟩, hd⟩
  cases b
  · apply Prod.ext
    · simpa [bandNear, min_eq_left hp.le,
        min_eq_left hq.le] using congrArg (fun z => z.1.1) h
    · have hy := congrArg (fun z => z.1.2) h
      simp only [bandNear, Bool.false_eq, if_pos,
        min_eq_left hp.le, min_eq_left hq.le] at hy
      linarith
  · apply Prod.ext
    · have hx := congrArg (fun z => z.1.1) h
      simp only [bandNear, Bool.true_eq_false, if_false,
        min_eq_left hp.le, min_eq_left hq.le] at hx
      linarith
    · have hy := congrArg (fun z => z.1.2) h
      simp only [bandNear, Bool.true_eq_false, if_false,
        min_eq_left hp.le, min_eq_left hq.le] at hy
      linarith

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

/-- Away from the finite polygon-vertex saturation, signed band--cap
coordinates are injective in the full equivalence closure. -/
theorem seamMap_injective_of_offExceptional
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {p q : SeamDomain B f d}
    (hpExc :
      rawCapTriangle B f d (capNear B f d p) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (hqExc :
      rawCapTriangle B f d (capNear B f d q) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (h : seamMap B f d p = seamMap B f d q) :
    p = q := by
  by_cases hpPos : 0 < p.1.2
  · have hp0 : 0 ≤ p.1.2 := hpPos.le
    have hpOpen := capNear_open_of_pos B f d p hpPos
    by_cases hq0 : 0 ≤ q.1.2
    · apply eq_of_capNear_eq B f d hp0 hq0
      apply PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
        B f d hpOpen
      simpa [seamMap, hp0, hq0] using h
    · have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawCapTriangle B f d (capNear B f d p))
            (rawBand B (d : G.Dart).1 (bandNear B f d q)) :=
        Quotient.exact (by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, bandMap, quotientMap] at h; exact h)
      have hraw :=
        PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
          B f d (capNear B f d p) hpOpen heqv
      simp [rawBand, rawCapTriangle] at hraw
  · by_cases hpNeg : p.1.2 < 0
    · have hp0 : ¬0 ≤ p.1.2 := by linarith
      have hpOpen := bandNear_open_of_neg B f d p hpNeg
      by_cases hqNeg : q.1.2 < 0
      · have hq0 : ¬0 ≤ q.1.2 := by linarith
        apply eq_of_bandNear_eq B f d hpNeg hqNeg
        apply PolygonalSurfaceInteriors.bandMap_injective_on_open
          B (d : G.Dart).1 hpOpen
        simpa [seamMap, hp0, hq0] using h
      · have hq0 : 0 ≤ q.1.2 := le_of_not_gt hqNeg
        have heqv :
            Relation.EqvGen (ElementaryGlue B)
              (rawBand B (d : G.Dart).1 (bandNear B f d p))
              (rawCapTriangle B f d (capNear B f d q)) :=
          Quotient.exact (by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, bandMap, quotientMap] at h; exact h)
        have hraw :=
          PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
            B (d : G.Dart).1 (bandNear B f d p) hpOpen heqv
        simp [rawBand, rawCapTriangle] at hraw
    · have hpZero : p.1.2 = 0 := by linarith
      have hp0 : 0 ≤ p.1.2 := hpZero.ge
      by_cases hqPos : 0 < q.1.2
      · have hq0 : 0 ≤ q.1.2 := hqPos.le
        have hqOpen := capNear_open_of_pos B f d q hqPos
        have hcap :
            capNear B f d q = capNear B f d p := by
          apply
            PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
              B f d hqOpen
          simpa [seamMap, hp0, hq0] using h.symm
        exact eq_of_capNear_eq B f d hp0 hq0 hcap.symm
      · by_cases hqNeg : q.1.2 < 0
        · have hq0 : ¬0 ≤ q.1.2 := by linarith
          have hqOpen := bandNear_open_of_neg B f d q hqNeg
          have heqv :
              Relation.EqvGen (ElementaryGlue B)
                (rawBand B (d : G.Dart).1 (bandNear B f d q))
                (rawCapTriangle B f d (capNear B f d p)) :=
            Quotient.exact (by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, bandMap, quotientMap] at h; exact h.symm)
          have hraw :=
            PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
              B (d : G.Dart).1 (bandNear B f d q) hqOpen heqv
          simp [rawBand, rawCapTriangle] at hraw
        · have hqZero : q.1.2 = 0 := by linarith
          have hq0 : 0 ≤ q.1.2 := hqZero.ge
          have hquot :
              quotientMap B (rawCapTriangle B f d (capNear B f d p)) =
                quotientMap B
                  (rawCapTriangle B f d (capNear B f d q)) := by
            simpa [seamMap, hp0, hq0, capTriangleMap] using h
          have heqv :
              Relation.EqvGen (ElementaryGlue B)
                (rawCapTriangle B f d (capNear B f d p))
                (rawCapTriangle B f d (capNear B f d q)) :=
            Quotient.exact hquot
          rcases
              PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
                B heqv hpExc with heq | hstep
          · have hcap : capNear B f d p = capNear B f d q :=
              rawCapFixed_injective B f d heq
            exact eq_of_capNear_eq B f d hp0 hq0 hcap
          · let tp : SegmentParam B d 0 :=
              ⟨p.1.1, p.2.1.le, by
                simpa [segmentLength] using p.2.2.1.le⟩
            have hcp :=
              capNear_eq_capBaseSegment B f d p hpZero
            let j : PolygonalGlueClosed.GlueIndex B :=
              Sum.inr (Sum.inl ⟨f, d⟩)
            have ht :
                PolygonalGlueClosed.IsInteriorParam
                  (j := j) tp := by
              simpa [j, tp, PolygonalGlueClosed.IsInteriorParam,
                PolygonalGlueClosed.glueLength, segmentLength] using
                And.intro p.2.1 p.2.2.1
            have hs :
                rawCapTriangle B f d (capNear B f d p) =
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
              rawBand, rawCapTriangle] at hkind
            omega

/-- The signed seam domain with the finite cone-point saturation removed. -/
abbrev OffExceptionalDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  {p : SeamDomain B f d //
    rawCapTriangle B f d (capNear B f d p) ∉
      PolygonalGlueBounded.glueExceptionalSet B}

private theorem continuous_rawCapNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous
      (fun p : SeamDomain B f d =>
        rawCapTriangle B f d (capNear B f d p)) := by
  exact continuous_inr.comp
    (continuous_inr.comp
      (continuous_inl.comp
        (continuous_sigmaMk.comp
          (continuous_sigmaMk.comp
            (continuous_capNear B f d)))))

theorem isOpen_offExceptional
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    IsOpen
      {p : SeamDomain B f d |
        rawCapTriangle B f d (capNear B f d p) ∉
          PolygonalGlueBounded.glueExceptionalSet B} := by
  exact
    ((PolygonalGlueBounded.glueExceptionalSet_finite B).isClosed.preimage
      (continuous_rawCapNear B f d)).isOpen_compl

/-- Restriction of the band--cap seam map to its non-cone part. -/
noncomputable def offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    OffExceptionalDomain B f d → PolygonalSurface B :=
  fun p => seamMap B f d p.1

theorem continuous_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (offExceptionalMap B f d) :=
  (continuous_seamMap B f d).comp continuous_subtype_val

theorem injective_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Function.Injective (offExceptionalMap B f d) := by
  intro p q h
  apply Subtype.ext
  exact seamMap_injective_of_offExceptional B f d p.2 q.2 h

/-- Standard complex signed coordinates on the band--cap seam domain. -/
noncomputable def offExceptionalCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    OffExceptionalDomain B f d → ℂ :=
  fun p => Complex.equivRealProdCLM.symm p.1.1

theorem offExceptionalCoord_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (offExceptionalCoord B f d) := by
  have h₁ :
      Topology.IsOpenEmbedding
        (Subtype.val :
          OffExceptionalDomain B f d → SeamDomain B f d) :=
    (isOpen_offExceptional B f d).isOpenEmbedding_subtypeVal
  have h₂ :
      Topology.IsOpenEmbedding
        (Subtype.val : SeamDomain B f d → ℝ × ℝ) :=
    (isOpen_seamDomain B f d).isOpenEmbedding_subtypeVal
  exact
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
      (h₂.comp h₁)

/-! ## Openness in the polygonal quotient -/

def offExceptionalReal
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    OffExceptionalDomain B f d → ℝ × ℝ :=
  fun p => p.1.1

theorem offExceptionalReal_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (offExceptionalReal B f d) := by
  have h₁ :
      Topology.IsOpenEmbedding
        (Subtype.val :
          OffExceptionalDomain B f d → SeamDomain B f d) :=
    (isOpen_offExceptional B f d).isOpenEmbedding_subtypeVal
  have h₂ :
      Topology.IsOpenEmbedding
        (Subtype.val : SeamDomain B f d → ℝ × ℝ) :=
    (isOpen_seamDomain B f d).isOpenEmbedding_subtypeVal
  exact h₂.comp h₁

def realImage
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) : Set (ℝ × ℝ) :=
  offExceptionalReal B f d '' s

theorem isOpen_realImage
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)} (hs : IsOpen s) :
    IsOpen (realImage B f d s) :=
  (offExceptionalReal_isOpenEmbedding B f d).isOpenMap s hs

/-- Signed normal coordinate read from the closed cap triangle. -/
noncomputable def capSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f d) : ℝ × ℝ :=
  (q.1 0 + RibbonBoundaryGeometry.faceStepLength B d / 2, q.1 1)

theorem continuous_capSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (capSignedCoord B f d) := by
  unfold capSignedCoord
  fun_prop

def capCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) :
    Set (CapMetricGluing.FaceTriangle B f d) :=
  {q | capSignedCoord B f d q ∈ realImage B f d s}

theorem isOpen_capCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)} (hs : IsOpen s) :
    IsOpen (capCollarSet B f d s) :=
  (isOpen_realImage B f d hs).preimage
    (continuous_capSignedCoord B f d)

/-- Signed normal coordinate read from the paired closed band. -/
noncomputable def bandSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : RibbonBandGluing.BandRectangleCell B (d : G.Dart).1) :
    ℝ × ℝ :=
  if (d : G.Dart).2 = false then
    (q.1.1, q.1.2 - B.width (d : G.Dart).1)
  else
    (1 - q.1.1, -q.1.2)

theorem continuous_bandSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (bandSignedCoord B f d) := by
  rcases d with ⟨⟨e, b⟩, hd⟩
  cases b
  · change Continuous
      (fun q : RibbonBandGluing.BandRectangleCell B e =>
        (q.1.1, q.1.2 - B.width e))
    fun_prop
  · change Continuous
      (fun q : RibbonBandGluing.BandRectangleCell B e =>
        (1 - q.1.1, -q.1.2))
    fun_prop

def bandCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) :
    Set (RibbonBandGluing.BandRectangleCell B (d : G.Dart).1) :=
  {q | bandSignedCoord B f d q ∈ realImage B f d s}

theorem isOpen_bandCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)} (hs : IsOpen s) :
    IsOpen (bandCollarSet B f d s) :=
  (isOpen_realImage B f d hs).preimage
    (continuous_bandSignedCoord B f d)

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

private theorem rawBandFixed_isOpenEmbedding
    (B : RibbonBlueprint G) (e : G.Edge) :
    Topology.IsOpenEmbedding (rawBand B e) := by
  exact Topology.IsOpenEmbedding.inr.comp
    (Topology.IsOpenEmbedding.inl.comp
      Topology.IsOpenEmbedding.sigmaMk)

def rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) : Set (RawCell B) :=
  rawCapTriangle B f d '' capCollarSet B f d s ∪
    rawBand B (d : G.Dart).1 '' bandCollarSet B f d s

theorem isOpen_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)} (hs : IsOpen s) :
    IsOpen (rawSeamSet B f d s) := by
  exact
    ((rawCapFixed_isOpenEmbedding B f d).isOpenMap
      _ (isOpen_capCollarSet B f d hs)).union
    ((rawBandFixed_isOpenEmbedding B (d : G.Dart).1).isOpenMap
      _ (isOpen_bandCollarSet B f d hs))

theorem capNear_mem_capCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2) :
    capNear B f d p.1 ∈ capCollarSet B f d s := by
  change capSignedCoord B f d (capNear B f d p.1) ∈
    offExceptionalReal B f d '' s
  refine ⟨p, hp, ?_⟩
  apply Prod.ext
  · simp [capSignedCoord, capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      offExceptionalReal]
    ring
  · simp [capSignedCoord, capNear,
      PolygonalPlanarCoordinates.baseNormalPoint,
      offExceptionalReal, max_eq_left hdepth]

theorem bandNear_mem_bandCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0) :
    bandNear B f d p.1 ∈ bandCollarSet B f d s := by
  change bandSignedCoord B f d (bandNear B f d p.1) ∈
    offExceptionalReal B f d '' s
  refine ⟨p, hp, ?_⟩
  rcases d with ⟨⟨e, b⟩, hd⟩
  cases b
  · apply Prod.ext <;>
      simp [bandSignedCoord, bandNear, offExceptionalReal,
        min_eq_left hdepth]
  · apply Prod.ext <;>
      simp [bandSignedCoord, bandNear, offExceptionalReal,
        min_eq_left hdepth]

theorem mem_capCollarSet_iff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (q : CapMetricGluing.FaceTriangle B f d) :
    q ∈ capCollarSet B f d s ↔
      ∃ p : OffExceptionalDomain B f d,
        p ∈ s ∧ 0 ≤ p.1.1.2 ∧ capNear B f d p.1 = q := by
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
    ext i
    fin_cases i
    · change
        -RibbonBoundaryGeometry.faceStepLength B d / 2 +
            p.1.1.1 = q.1 0
      change p.1.1.1 =
        q.1 0 + RibbonBoundaryGeometry.faceStepLength B d / 2 at hx
      linarith
    · change max p.1.1.2 0 = q.1 1
      rw [max_eq_left hdepth]
      exact hy
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact capNear_mem_capCollarSet B f d p hp hdepth

theorem mem_bandCollarSet_iff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (q : RibbonBandGluing.BandRectangleCell B (d : G.Dart).1) :
    q ∈ bandCollarSet B f d s ↔
      ∃ p : OffExceptionalDomain B f d,
        p ∈ s ∧ p.1.1.2 ≤ 0 ∧ bandNear B f d p.1 = q := by
  constructor
  · rintro ⟨p, hp, hcoord⟩
    rcases d with ⟨⟨e, b⟩, hd⟩
    cases b
    · have hx := congrArg Prod.fst hcoord
      have hy := congrArg Prod.snd hcoord
      simp only [offExceptionalReal, bandSignedCoord,
        Bool.false_eq, if_pos] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by
        linarith [q.2.2.2.2]
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · change B.width e + min p.1.1.2 0 = q.1.2
        rw [min_eq_left hdepth]
        linarith
    · have hx := congrArg Prod.fst hcoord
      have hy := congrArg Prod.snd hcoord
      simp only [offExceptionalReal, bandSignedCoord,
        Bool.true_eq_false, if_false] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by
        linarith [q.2.2.2.1]
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change 1 - p.1.1.1 = q.1.1
        linarith
      · change -min p.1.1.2 0 = q.1.2
        rw [min_eq_left hdepth]
        linarith
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact bandNear_mem_bandCollarSet B f d p hp hdepth

theorem zero_raw_representatives
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    ∃ t : PolygonalGlueClosed.GlueParam B
        (Sum.inr (Sum.inl ⟨f, d⟩)),
      PolygonalGlueClosed.IsInteriorParam t ∧
      rawBand B (d : G.Dart).1 (bandNear B f d p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inl ⟨f, d⟩)) false t ∧
      rawCapTriangle B f d (capNear B f d p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inl ⟨f, d⟩)) true t := by
  let t : SegmentParam B d 0 :=
    ⟨p.1.1, p.2.1.le, by
      simpa [segmentLength] using p.2.2.1.le⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [t, PolygonalGlueClosed.IsInteriorParam,
      PolygonalGlueClosed.glueLength, segmentLength] using
      And.intro p.2.1 p.2.2.1
  · rw [bandNear_eq_bandLongBoundary B f d p hp]
    rfl
  · rw [capNear_eq_capBaseSegment B f d p hp]
    rfl

private theorem eqvGen_from_cap_mem_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f d (capNear B f d p.1)) x) :
    x ∈ rawSeamSet B f d s := by
  by_cases hpos : 0 < p.1.1.2
  · have hopen := capNear_open_of_pos B f d p.1 hpos
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
        B f d (capNear B f d p.1) hopen heq
    rw [hx]
    exact Or.inl
      ⟨capNear B f d p.1,
        capNear_mem_capCollarSet B f d p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, ht, hband, hcap⟩ :=
      zero_raw_representatives B f d p.1 hzero
    rcases
        PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
          B heq p.2 with hx | hx
    · rw [← hx]
      exact Or.inl
        ⟨capNear B f d p.1,
          capNear_mem_capCollarSet B f d p hp hdepth, rfl⟩
    · have hpartner :=
        PolygonalGlueBounded.eq_partner_of_symmStep_glueSide
          B (Sum.inr (Sum.inl ⟨f, d⟩)) t true ht
          (hcap ▸ p.2) (hcap ▸ hx)
      have hxb :
          x = rawBand B (d : G.Dart).1 (bandNear B f d p.1) := by
        calc
          x = PolygonalGlueClosed.glueSide B
              (Sum.inr (Sum.inl ⟨f, d⟩)) (!true) t := hpartner
          _ = PolygonalGlueClosed.glueSide B
              (Sum.inr (Sum.inl ⟨f, d⟩)) false t := by simp
          _ = rawBand B (d : G.Dart).1
              (bandNear B f d p.1) := hband.symm
      rw [hxb]
      exact Or.inr
        ⟨bandNear B f d p.1,
          bandNear_mem_bandCollarSet B f d p hp hzero.le, rfl⟩

private theorem eqvGen_from_band_mem_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawBand B (d : G.Dart).1 (bandNear B f d p.1)) x) :
    x ∈ rawSeamSet B f d s := by
  by_cases hneg : p.1.1.2 < 0
  · have hopen := bandNear_open_of_neg B f d p.1 hneg
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
        B (d : G.Dart).1 (bandNear B f d p.1) hopen heq
    rw [hx]
    exact Or.inr
      ⟨bandNear B f d p.1,
        bandNear_mem_bandCollarSet B f d p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, _ht, hband, hcap⟩ :=
      zero_raw_representatives B f d p.1 hzero
    have hglue :
        Relation.EqvGen (ElementaryGlue B)
          (rawCapTriangle B f d (capNear B f d p.1))
          (rawBand B (d : G.Dart).1 (bandNear B f d p.1)) := by
      rw [hcap, hband]
      exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _
          ((PolygonalGlueClosed.elementaryGlue_iff_exists_index B).mpr
            ⟨Sum.inr (Sum.inl ⟨f, d⟩), t, rfl, rfl⟩))
    apply eqvGen_from_cap_mem_rawSeamSet
      B f d p hp hzero.ge
    exact Relation.EqvGen.trans _ _ _ hglue heq

theorem quotient_preimage_image_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) :
    quotientMap B ⁻¹' (quotientMap B '' rawSeamSet B f d s) =
      rawSeamSet B f d s := by
  ext x
  constructor
  · rintro ⟨r, hr, hquot⟩
    have heq :
        Relation.EqvGen (ElementaryGlue B) r x :=
      Quotient.exact hquot
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_capCollarSet_iff B f d q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_cap_mem_rawSeamSet
        B f d p hp hdepth heq
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_bandCollarSet_iff B f d q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_band_mem_rawSeamSet
        B f d p hp hdepth heq
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem image_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) :
    offExceptionalMap B f d '' s =
      quotientMap B '' rawSeamSet B f d s := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_cases hdepth : 0 ≤ p.1.1.2
    · refine ⟨rawCapTriangle B f d (capNear B f d p.1), ?_, ?_⟩
      · exact Or.inl
          ⟨capNear B f d p.1,
            capNear_mem_capCollarSet B f d p hp hdepth, rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, capTriangleMap]
    · refine
        ⟨rawBand B (d : G.Dart).1 (bandNear B f d p.1), ?_, ?_⟩
      · exact Or.inr
          ⟨bandNear B f d p.1,
            bandNear_mem_bandCollarSet B f d p hp
              (le_of_lt (lt_of_not_ge hdepth)), rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, bandMap]
  · rintro ⟨r, hr, rfl⟩
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_capCollarSet_iff B f d q).mp hq
      refine ⟨p, hp, ?_⟩
      simp [offExceptionalMap, seamMap, hdepth, capTriangleMap, hpq]
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_bandCollarSet_iff B f d q).mp hq
      refine ⟨p, hp, ?_⟩
      by_cases hneg : p.1.1.2 < 0
      · have hnge : ¬0 ≤ p.1.1.2 := by linarith
        simp [offExceptionalMap, seamMap, hnge, bandMap, hpq]
      · have hzero : p.1.1.2 = 0 := by linarith
        rw [show offExceptionalMap B f d p =
            capTriangleMap B f d (capNear B f d p.1) by
          simp [offExceptionalMap, seamMap, hzero]]
        rw [← hpq]
        exact (quotient_bandNear_eq_capNear B f d p.1 hzero).symm

theorem offExceptionalMap_isOpenMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    IsOpenMap (offExceptionalMap B f d) := by
  intro s hs
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen
    (quotientMap B ⁻¹' (offExceptionalMap B f d '' s))
  rw [image_offExceptionalMap B f d s,
    quotient_preimage_image_rawSeamSet B f d s]
  exact isOpen_rawSeamSet B f d hs

/-- The non-cone band--cap seam parameterization is a genuine open
embedding into the polygonal quotient. -/
theorem offExceptionalMap_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (offExceptionalMap B f d) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_offExceptionalMap B f d)
    (injective_offExceptionalMap B f d)
    (offExceptionalMap_isOpenMap B f d)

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

/-- Every band--cap seam has a positive-depth, nonexceptional point. -/
noncomputable instance offExceptionalDomainNonempty
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Nonempty (OffExceptionalDomain B f d) := by
  let S := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) S
  have hS : 0 < S :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hS1 : 1 ≤ S := faceStepLength_one_le B d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos
      (RibbonBoundaryGeometry.capRadius_pos B f) hS.le
      (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d)
  let p : ℝ × ℝ := (1 / 2, H / (4 * S))
  have hp :
      p ∈ {z : ℝ × ℝ |
        0 < z.1 ∧ z.1 < 1 ∧
          -B.width (d : G.Dart).1 < z.2 ∧
          0 < H * z.1 - (S / 2) * z.2 ∧
          0 < H * (S - z.1) - (S / 2) * z.2} := by
    dsimp only [p]
    have hden : 0 < 4 * S := by positivity
    constructor
    · norm_num
    constructor
    · norm_num
    constructor
    · have hw := B.width_pos (d : G.Dart).1
      have hy : 0 < H / (4 * S) := div_pos hH hden
      linarith
    constructor
    · field_simp [ne_of_gt hS]
      nlinarith
    · field_simp [ne_of_gt hS]
      nlinarith
  let ps : SeamDomain B f d := ⟨p, hp⟩
  have hopen :
      PolygonalSurfaceInteriors.InOpenFaceTriangle B f d
        (capNear B f d ps) := by
    apply capNear_open_of_pos
    change 0 < H / (4 * S)
    positivity
  exact ⟨⟨ps,
    openCap_not_exceptional B f d (capNear B f d ps) hopen⟩⟩

/-- Every strict-interior band--cap gluing point outside the finite
exceptional set lies in the range of the signed seam chart. -/
theorem quotient_glueSide_mem_range_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t : PolygonalGlueClosed.GlueParam B
      (Sum.inr (Sum.inl ⟨f, d⟩)))
    (ht : PolygonalGlueClosed.IsInteriorParam t)
    (hnot :
      PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inl ⟨f, d⟩)) true t ∉
        PolygonalGlueBounded.glueExceptionalSet B) :
    quotientMap B
        (PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inl ⟨f, d⟩)) true t) ∈
      Set.range (offExceptionalMap B f d) := by
  have ht' : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    simpa [PolygonalGlueClosed.IsInteriorParam,
      PolygonalGlueClosed.glueLength, segmentLength] using ht
  have hH :=
    IsoscelesCapTriangle.height_pos
      (RibbonBoundaryGeometry.capRadius_pos B f)
      (RibbonBoundaryGeometry.faceStepLength_pos B d).le
      (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d)
  have hsone := faceStepLength_one_le B (d : G.Dart)
  let p : SeamDomain B f d :=
    ⟨((t : ℝ), 0), ht'.1, ht'.2, by
      linarith [B.width_pos (d : G.Dart).1], by
      nlinarith [mul_pos hH ht'.1], by
      have : 0 <
          RibbonBoundaryGeometry.faceStepLength B d - (t : ℝ) := by
        linarith
      nlinarith [mul_pos hH this]⟩
  have hraw :
      rawCapTriangle B f d (capNear B f d p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inl ⟨f, d⟩)) true t := by
    rw [capNear_eq_capBaseSegment B f d p (by rfl)]
    rfl
  let q : OffExceptionalDomain B f d := ⟨p, hraw ▸ hnot⟩
  refine ⟨q, ?_⟩
  change seamMap B f d p =
    quotientMap B
      (PolygonalGlueClosed.glueSide B
        (Sum.inr (Sum.inl ⟨f, d⟩)) true t)
  rw [← hraw]
  simp [seamMap, capTriangleMap, p]

end PolygonalBandCapSeam
end SdpBounds
