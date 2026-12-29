import SdpBounds.Proofs.PolygonalGlueBounded
import SdpBounds.Proofs.PolygonalPlanarCoordinates
import Mathlib.Topology.Piecewise

/-!
# Literal Euclidean charts across consecutive cap triangles

Two consecutive isosceles cap triangles share equal-radius legs.  Euclidean
arclength from the common apex and signed perpendicular distance give a
two-sided collar away from the apex and base endpoints.
-/

namespace SdpBounds
namespace PolygonalCapSeam

open Multigraph
open PolygonalSurfaceQuotient
open RibbonCellComplex
open RibbonBoundaryGeometry

variable {G : Multigraph}

abbrev NextDart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  CapCombinatorics.successor B.rotationSystem f d

/-- Euclidean extension normal to the right leg of the current triangle.
Positive signed depth points into that triangle. -/
noncomputable def rightNormalPoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t s : ℝ) : IsoscelesCapTriangle.EuclideanPlane :=
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  !₂[
    t * S / (2 * R) - s * H / R,
    H * (1 - t / R) - s * S / (2 * R)]

/-- Euclidean extension normal to the left leg of the successor triangle.
Negative signed depth points into that triangle. -/
noncomputable def leftNormalPoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t s : ℝ) : IsoscelesCapTriangle.EuclideanPlane :=
  let k := NextDart B f d
  let R := capRadius B f
  let S := faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  !₂[
    -t * S / (2 * R) - s * H / R,
    H * (1 - t / R) + s * S / (2 * R)]

/-- Open collar domain.  Besides `0 < t < R`, the four inequalities say
that the normal extensions have not crossed either non-shared side. -/
abbrev SeamDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  {p : ℝ × ℝ //
    0 < p.1 ∧ p.1 < capRadius B f ∧
      0 < (rightNormalPoint B f d p.1 p.2) 1 ∧
      0 <
        IsoscelesCapTriangle.height
            (capRadius B f) (faceStepLength B d) *
              ((rightNormalPoint B f d p.1 p.2) 0 +
                faceStepLength B d / 2) -
          (faceStepLength B d / 2) *
            (rightNormalPoint B f d p.1 p.2) 1 ∧
      0 < (leftNormalPoint B f d p.1 p.2) 1 ∧
      0 <
        IsoscelesCapTriangle.height
            (capRadius B f)
            (faceStepLength B (NextDart B f d)) *
              (faceStepLength B (NextDart B f d) / 2 -
                (leftNormalPoint B f d p.1 p.2) 0) -
          (faceStepLength B (NextDart B f d) / 2) *
            (leftNormalPoint B f d p.1 p.2) 1 ∧
      0 < (rightNormalPoint B f d p.1 p.2) 0 ∧
      (leftNormalPoint B f d p.1 p.2) 0 < 0}

theorem isOpen_seamDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    IsOpen
      {p : ℝ × ℝ |
        0 < p.1 ∧ p.1 < capRadius B f ∧
          0 < (rightNormalPoint B f d p.1 p.2) 1 ∧
          0 <
            IsoscelesCapTriangle.height
                (capRadius B f) (faceStepLength B d) *
                  ((rightNormalPoint B f d p.1 p.2) 0 +
                    faceStepLength B d / 2) -
              (faceStepLength B d / 2) *
                (rightNormalPoint B f d p.1 p.2) 1 ∧
          0 < (leftNormalPoint B f d p.1 p.2) 1 ∧
          0 <
            IsoscelesCapTriangle.height
                (capRadius B f)
                (faceStepLength B (NextDart B f d)) *
                  (faceStepLength B (NextDart B f d) / 2 -
                    (leftNormalPoint B f d p.1 p.2) 0) -
              (faceStepLength B (NextDart B f d) / 2) *
                (leftNormalPoint B f d p.1 p.2) 1 ∧
          0 < (rightNormalPoint B f d p.1 p.2) 0 ∧
          (leftNormalPoint B f d p.1 p.2) 0 < 0} := by
  have h₁ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {p : ℝ × ℝ | p.1 < capRadius B f} :=
    isOpen_lt continuous_fst continuous_const
  have h₃ : IsOpen {p : ℝ × ℝ |
      (0 : ℝ) < (rightNormalPoint B f d p.1 p.2) 1} :=
    isOpen_lt continuous_const (by
      unfold rightNormalPoint
      fun_prop)
  have h₄ : IsOpen {p : ℝ × ℝ |
      (0 : ℝ) <
        IsoscelesCapTriangle.height
            (capRadius B f) (faceStepLength B d) *
              ((rightNormalPoint B f d p.1 p.2) 0 +
                faceStepLength B d / 2) -
          (faceStepLength B d / 2) *
            (rightNormalPoint B f d p.1 p.2) 1} :=
    isOpen_lt continuous_const (by
      unfold rightNormalPoint
      fun_prop)
  have h₅ : IsOpen {p : ℝ × ℝ |
      (0 : ℝ) < (leftNormalPoint B f d p.1 p.2) 1} :=
    isOpen_lt continuous_const (by
      unfold leftNormalPoint
      fun_prop)
  have h₆ : IsOpen {p : ℝ × ℝ |
      (0 : ℝ) <
        IsoscelesCapTriangle.height
            (capRadius B f)
            (faceStepLength B (NextDart B f d)) *
              (faceStepLength B (NextDart B f d) / 2 -
                (leftNormalPoint B f d p.1 p.2) 0) -
          (faceStepLength B (NextDart B f d) / 2) *
            (leftNormalPoint B f d p.1 p.2) 1} :=
    isOpen_lt continuous_const (by
      unfold leftNormalPoint
      fun_prop)
  have h₇ : IsOpen {p : ℝ × ℝ |
      (0 : ℝ) < (rightNormalPoint B f d p.1 p.2) 0} :=
    isOpen_lt continuous_const (by
      unfold rightNormalPoint
      fun_prop)
  have h₈ : IsOpen {p : ℝ × ℝ |
      (leftNormalPoint B f d p.1 p.2) 0 < (0 : ℝ)} :=
    isOpen_lt (by
      unfold leftNormalPoint
      fun_prop) continuous_const
  simpa only [Set.setOf_and] using
    h₁.inter (h₂.inter
      (h₃.inter (h₄.inter (h₅.inter
        (h₆.inter (h₇.inter h₈))))))

private theorem rightNear_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) :
    rightNormalPoint B f d p.1.1 (max p.1.2 0) ∈
      convexHull ℝ
        (CapMetricGluing.vertexSet
          (capRadius B f) (faceStepLength B d)) := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B d
  have htri : S < 2 * R :=
    faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hS.le htri
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR hS.le htri
  apply PolygonalPlanarCoordinates.closedFacePlane_mem_triangle B f d
  unfold PolygonalPlanarCoordinates.InClosedFacePlane
  dsimp only [R, S, H]
  constructor
  · by_cases hs : 0 ≤ p.1.2
    · rw [max_eq_left hs]
      exact p.2.2.2.1.le
    · rw [max_eq_right (le_of_not_ge hs)]
      unfold rightNormalPoint
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [zero_mul, zero_div, sub_zero]
      have htR := p.2.2.1
      change p.1.1 < R at htR
      change 0 ≤ H * (1 - p.1.1 / R)
      have : 0 < 1 - p.1.1 / R := by
        rw [sub_pos, div_lt_one hR]
        exact htR
      positivity
  constructor
  · by_cases hs : 0 ≤ p.1.2
    · rw [max_eq_left hs]
      exact p.2.2.2.2.1.le
    · rw [max_eq_right (le_of_not_ge hs)]
      unfold rightNormalPoint
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [zero_mul, zero_div, sub_zero]
      have ht0 := p.2.1
      change 0 ≤
        H * (p.1.1 * S / (2 * R) + S / 2) -
          (S / 2) * (H * (1 - p.1.1 / R))
      have heq :
          H * (p.1.1 * S / (2 * R) + S / 2) -
              (S / 2) * (H * (1 - p.1.1 / R)) =
            H * S * p.1.1 / R := by
        field_simp [ne_of_gt hR]
        ring
      rw [heq]
      positivity
  · unfold rightNormalPoint
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs0 : 0 ≤ max p.1.2 0 := le_max_right _ _
    let s := max p.1.2 0
    change 0 ≤
      H * (S / 2 - (p.1.1 * S / (2 * R) - s * H / R)) -
        (S / 2) *
          (H * (1 - p.1.1 / R) - s * S / (2 * R))
    have heq :
        H * (S / 2 - (p.1.1 * S / (2 * R) - s * H / R)) -
            (S / 2) *
              (H * (1 - p.1.1 / R) - s * S / (2 * R)) =
          s * R := by
      field_simp [ne_of_gt hR] at hHsq ⊢
      nlinarith
    rw [heq]
    exact mul_nonneg hs0 hR.le

/-- Current-triangle representative, clamped to the shared right leg on
the negative side. -/
noncomputable def rightNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    SeamDomain B f d → CapMetricGluing.FaceTriangle B f d :=
  fun p =>
    ⟨rightNormalPoint B f d p.1.1 (max p.1.2 0),
      rightNear_mem B f d p⟩

theorem continuous_rightNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (rightNear B f d) := by
  apply Continuous.subtype_mk
  unfold rightNormalPoint
  fun_prop

private theorem leftNear_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) :
    leftNormalPoint B f d p.1.1 (min p.1.2 0) ∈
      convexHull ℝ
        (CapMetricGluing.vertexSet
          (capRadius B f)
          (faceStepLength B (NextDart B f d))) := by
  let k := NextDart B f d
  let R := capRadius B f
  let S := faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B k
  have htri : S < 2 * R :=
    faceStepLength_lt_two_capRadius B f k
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hS.le htri
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR hS.le htri
  apply PolygonalPlanarCoordinates.closedFacePlane_mem_triangle B f k
  unfold PolygonalPlanarCoordinates.InClosedFacePlane
  dsimp only [R, S, H, k]
  constructor
  · by_cases hs : p.1.2 ≤ 0
    · rw [min_eq_left hs]
      exact p.2.2.2.2.2.1.le
    · rw [min_eq_right (le_of_not_ge hs)]
      unfold leftNormalPoint
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [zero_mul, zero_div, add_zero]
      have htR := p.2.2.1
      change p.1.1 < R at htR
      change 0 ≤ H * (1 - p.1.1 / R)
      have : 0 < 1 - p.1.1 / R := by
        rw [sub_pos, div_lt_one hR]
        exact htR
      positivity
  constructor
  · unfold leftNormalPoint
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs0 : min p.1.2 0 ≤ 0 := min_le_right _ _
    let s := min p.1.2 0
    change 0 ≤
      H * (-p.1.1 * S / (2 * R) - s * H / R + S / 2) -
        (S / 2) *
          (H * (1 - p.1.1 / R) + s * S / (2 * R))
    have heq :
        H * (-p.1.1 * S / (2 * R) - s * H / R + S / 2) -
            (S / 2) *
              (H * (1 - p.1.1 / R) + s * S / (2 * R)) =
          -s * R := by
      field_simp [ne_of_gt hR] at hHsq ⊢
      nlinarith
    rw [heq]
    exact mul_nonneg (neg_nonneg.mpr hs0) hR.le
  · by_cases hs : p.1.2 ≤ 0
    · rw [min_eq_left hs]
      exact p.2.2.2.2.2.2.1.le
    · rw [min_eq_right (le_of_not_ge hs)]
      unfold leftNormalPoint
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [zero_mul, zero_div, sub_zero, add_zero]
      have ht0 := p.2.1
      change 0 ≤
        H * (S / 2 - (-p.1.1 * S / (2 * R))) -
          (S / 2) * (H * (1 - p.1.1 / R))
      have heq :
          H * (S / 2 - (-p.1.1 * S / (2 * R))) -
              (S / 2) * (H * (1 - p.1.1 / R)) =
            H * S * p.1.1 / R := by
        field_simp [ne_of_gt hR]
        ring
      rw [heq]
      positivity

/-- Successor-triangle representative, clamped to the common left leg on
the positive side. -/
noncomputable def leftNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    SeamDomain B f d →
      CapMetricGluing.FaceTriangle B f (NextDart B f d) :=
  fun p =>
    ⟨leftNormalPoint B f d p.1.1 (min p.1.2 0),
      leftNear_mem B f d p⟩

theorem continuous_leftNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (leftNear B f d) := by
  apply Continuous.subtype_mk
  unfold leftNormalPoint
  fun_prop

private theorem rightNear_eq_faceRightLeg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    rightNear B f d p =
      CapMetricGluing.faceRightLeg B f d
        ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩ := by
  apply Subtype.ext
  ext j
  fin_cases j <;>
    simp [rightNear, rightNormalPoint,
      CapMetricGluing.faceRightLeg, CapMetricGluing.rightLeg,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean,
      IsoscelesCapTriangle.apex,
      IsoscelesCapTriangle.rightBase, hp] <;>
    ring

private theorem leftNear_eq_faceLeftLeg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    leftNear B f d p =
      CapMetricGluing.faceLeftLeg B f (NextDart B f d)
        ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩ := by
  apply Subtype.ext
  ext j
  fin_cases j <;>
    simp [leftNear, leftNormalPoint,
      CapMetricGluing.faceLeftLeg, CapMetricGluing.leftLeg,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean,
      IsoscelesCapTriangle.apex,
      IsoscelesCapTriangle.leftBase, hp] <;>
    ring

theorem quotient_rightNear_eq_leftNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    capTriangleMap B f d (rightNear B f d p) =
      capTriangleMap B f (NextDart B f d) (leftNear B f d p) := by
  let t : CapMetricGluing.LegParam (capRadius B f) :=
    ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
  rw [rightNear_eq_faceRightLeg B f d p hp,
    leftNear_eq_faceLeftLeg B f d p hp]
  exact cap_seam_eq B f d t

/-- Map from signed radial seam coordinates to the polygonal quotient. -/
noncomputable def seamMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    SeamDomain B f d → PolygonalSurface B :=
  fun p =>
    if 0 ≤ p.1.2 then
      capTriangleMap B f d (rightNear B f d p)
    else
      capTriangleMap B f (NextDart B f d) (leftNear B f d p)

theorem continuous_seamMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (seamMap B f d) := by
  unfold seamMap
  apply Continuous.if_le
  · exact (continuous_capTriangleMap B f d).comp
      (continuous_rightNear B f d)
  · exact (continuous_capTriangleMap B f (NextDart B f d)).comp
      (continuous_leftNear B f d)
  · exact continuous_const
  · fun_prop
  · intro p hp
    exact quotient_rightNear_eq_leftNear B f d p hp.symm

theorem rightNear_open_of_pos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : 0 < p.1.2) :
    PolygonalSurfaceInteriors.InOpenFaceTriangle B f d
      (rightNear B f d p) := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B d
  have htri : S < 2 * R :=
    faceStepLength_lt_two_capRadius B f d
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR hS.le htri
  change PolygonalPlanarCoordinates.InOpenFacePlane B f d
    (rightNormalPoint B f d p.1.1 (max p.1.2 0))
  unfold PolygonalPlanarCoordinates.InOpenFacePlane
  rw [max_eq_left hp.le]
  constructor
  · exact p.2.2.2.1
  constructor
  · exact p.2.2.2.2.1
  · unfold rightNormalPoint
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change 0 <
      H * (S / 2 - (p.1.1 * S / (2 * R) - p.1.2 * H / R)) -
        (S / 2) *
          (H * (1 - p.1.1 / R) - p.1.2 * S / (2 * R))
    have heq :
        H * (S / 2 - (p.1.1 * S / (2 * R) - p.1.2 * H / R)) -
            (S / 2) *
              (H * (1 - p.1.1 / R) - p.1.2 * S / (2 * R)) =
          p.1.2 * R := by
      field_simp [ne_of_gt hR] at hHsq ⊢
      nlinarith
    rw [heq]
    exact mul_pos hp hR

theorem leftNear_open_of_neg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 < 0) :
    PolygonalSurfaceInteriors.InOpenFaceTriangle B f (NextDart B f d)
      (leftNear B f d p) := by
  let k := NextDart B f d
  let R := capRadius B f
  let S := faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B k
  have htri : S < 2 * R :=
    faceStepLength_lt_two_capRadius B f k
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR hS.le htri
  change PolygonalPlanarCoordinates.InOpenFacePlane B f k
    (leftNormalPoint B f d p.1.1 (min p.1.2 0))
  unfold PolygonalPlanarCoordinates.InOpenFacePlane
  rw [min_eq_left hp.le]
  constructor
  · exact p.2.2.2.2.2.1
  constructor
  · unfold leftNormalPoint
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change 0 <
      H * (-p.1.1 * S / (2 * R) - p.1.2 * H / R + S / 2) -
        (S / 2) *
          (H * (1 - p.1.1 / R) + p.1.2 * S / (2 * R))
    have heq :
        H * (-p.1.1 * S / (2 * R) - p.1.2 * H / R + S / 2) -
            (S / 2) *
              (H * (1 - p.1.1 / R) + p.1.2 * S / (2 * R)) =
          -p.1.2 * R := by
      field_simp [ne_of_gt hR] at hHsq ⊢
      nlinarith
    rw [heq]
    exact mul_pos (neg_pos.mpr hp) hR
  · exact p.2.2.2.2.2.2.1

private theorem eq_of_rightNear_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {p q : SeamDomain B f d}
    (hp : 0 ≤ p.1.2) (hq : 0 ≤ q.1.2)
    (h : rightNear B f d p = rightNear B f d q) :
    p = q := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B d
  have htri : S < 2 * R :=
    faceStepLength_lt_two_capRadius B f d
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR hS.le htri
  have hx := congrArg (fun z => z.1 0) h
  have hy := congrArg (fun z => z.1 1) h
  simp [rightNear, rightNormalPoint, max_eq_left hp,
    max_eq_left hq] at hx hy
  change
    p.1.1 * S / (2 * R) - p.1.2 * H / R =
      q.1.1 * S / (2 * R) - q.1.2 * H / R at hx
  change
    H * (1 - p.1.1 / R) - p.1.2 * S / (2 * R) =
      H * (1 - q.1.1 / R) - q.1.2 * S / (2 * R) at hy
  field_simp [ne_of_gt hR] at hHsq hx hy
  have hdet : 0 < S ^ 2 + 4 * H ^ 2 := by
    nlinarith [sq_pos_of_pos hR]
  have htprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1.1 - q.1.1) = 0 := by
    linear_combination S * hx - 2 * H * hy
  have hsprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1.2 - q.1.2) = 0 := by
    linear_combination -2 * H * hx - S * hy
  have ht : p.1.1 = q.1.1 := by
    have := (mul_eq_zero.mp htprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp this
  have hs : p.1.2 = q.1.2 := by
    have := (mul_eq_zero.mp hsprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp this
  apply Subtype.ext
  exact Prod.ext ht hs

private theorem eq_of_leftNear_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {p q : SeamDomain B f d}
    (hp : p.1.2 < 0) (hq : q.1.2 < 0)
    (h : leftNear B f d p = leftNear B f d q) :
    p = q := by
  let k := NextDart B f d
  let R := capRadius B f
  let S := faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B k
  have htri : S < 2 * R :=
    faceStepLength_lt_two_capRadius B f k
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR hS.le htri
  have hx := congrArg (fun z => z.1 0) h
  have hy := congrArg (fun z => z.1 1) h
  simp [leftNear, leftNormalPoint, min_eq_left hp.le,
    min_eq_left hq.le] at hx hy
  change
    -(p.1.1 * S) / (2 * R) - p.1.2 * H / R =
      -(q.1.1 * S) / (2 * R) - q.1.2 * H / R at hx
  change
    H * (1 - p.1.1 / R) + p.1.2 * S / (2 * R) =
      H * (1 - q.1.1 / R) + q.1.2 * S / (2 * R) at hy
  field_simp [ne_of_gt hR] at hHsq hx hy
  have hdet : 0 < S ^ 2 + 4 * H ^ 2 := by
    nlinarith [sq_pos_of_pos hR]
  have htprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1.1 - q.1.1) = 0 := by
    linear_combination -S * hx - 2 * H * hy
  have hsprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1.2 - q.1.2) = 0 := by
    linear_combination -2 * H * hx + S * hy
  have ht : p.1.1 = q.1.1 := by
    have := (mul_eq_zero.mp htprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp this
  have hs : p.1.2 = q.1.2 := by
    have := (mul_eq_zero.mp hsprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp this
  apply Subtype.ext
  exact Prod.ext ht hs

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

private noncomputable def rawCapCoordZero
    (B : RibbonBlueprint G) : RawCell B → ℝ
  | Sum.inr (Sum.inr (Sum.inl p)) => p.2.2.1 0
  | _ => 0

private theorem raw_rightNear_ne_raw_leftNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p q : SeamDomain B f d)
    (hp : 0 ≤ p.1.2) (hq : q.1.2 < 0) :
    rawCapTriangle B f d (rightNear B f d p) ≠
      rawCapTriangle B f (NextDart B f d) (leftNear B f d q) := by
  intro h
  have hx := congrArg (rawCapCoordZero B) h
  simp only [rawCapCoordZero, rawCapTriangle] at hx
  have hxp : 0 < (rightNear B f d p).1 0 := by
    simpa [rightNear, max_eq_left hp] using
      p.2.2.2.2.2.2.2.1
  have hxq : (leftNear B f d q).1 0 < 0 := by
    simpa [leftNear, min_eq_left hq.le] using
      q.2.2.2.2.2.2.2.2
  linarith

/-- Away from the finite polygon-vertex saturation, signed radial-cap
coordinates are injective in the full equivalence closure. -/
theorem seamMap_injective_of_offExceptional
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {p q : SeamDomain B f d}
    (hpExc :
      rawCapTriangle B f d (rightNear B f d p) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (hqExc :
      rawCapTriangle B f d (rightNear B f d q) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (h : seamMap B f d p = seamMap B f d q) :
    p = q := by
  by_cases hpPos : 0 < p.1.2
  · have hp0 : 0 ≤ p.1.2 := hpPos.le
    have hpOpen := rightNear_open_of_pos B f d p hpPos
    by_cases hq0 : 0 ≤ q.1.2
    · apply eq_of_rightNear_eq B f d hp0 hq0
      apply PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
        B f d hpOpen
      simpa [seamMap, hp0, hq0] using h
    · have hqNeg : q.1.2 < 0 := lt_of_not_ge hq0
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawCapTriangle B f d (rightNear B f d p))
            (rawCapTriangle B f (NextDart B f d)
              (leftNear B f d q)) :=
        by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, quotientMap] at h; exact Quotient.exact h
      have hraw :=
        PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
          B f d (rightNear B f d p) hpOpen heqv
      exfalso
      exact (raw_rightNear_ne_raw_leftNear B f d p q hp0 hqNeg)
        hraw.symm
  · by_cases hpNeg : p.1.2 < 0
    · have hp0 : ¬0 ≤ p.1.2 := by linarith
      have hpOpen := leftNear_open_of_neg B f d p hpNeg
      by_cases hqNeg : q.1.2 < 0
      · have hq0 : ¬0 ≤ q.1.2 := by linarith
        apply eq_of_leftNear_eq B f d hpNeg hqNeg
        apply PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
          B f (NextDart B f d) hpOpen
        simpa [seamMap, hp0, hq0] using h
      · have hq0 : 0 ≤ q.1.2 := le_of_not_gt hqNeg
        have heqv :
            Relation.EqvGen (ElementaryGlue B)
              (rawCapTriangle B f (NextDart B f d)
                (leftNear B f d p))
              (rawCapTriangle B f d (rightNear B f d q)) :=
          by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, quotientMap] at h; exact Quotient.exact h
        have hraw :=
          PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
            B f (NextDart B f d) (leftNear B f d p) hpOpen heqv
        exfalso
        exact
          (raw_rightNear_ne_raw_leftNear B f d q p
            hq0 hpNeg) hraw
    · have hpZero : p.1.2 = 0 := by linarith
      have hp0 : 0 ≤ p.1.2 := hpZero.ge
      by_cases hqPos : 0 < q.1.2
      · have hq0 : 0 ≤ q.1.2 := hqPos.le
        have hqOpen := rightNear_open_of_pos B f d q hqPos
        have hright :
            rightNear B f d q = rightNear B f d p := by
          apply
            PolygonalSurfaceInteriors.capTriangleMap_injective_on_open
              B f d hqOpen
          simpa [seamMap, hp0, hq0] using h.symm
        exact eq_of_rightNear_eq B f d hp0 hq0 hright.symm
      · by_cases hqNeg : q.1.2 < 0
        · have hq0 : ¬0 ≤ q.1.2 := by linarith
          have hqOpen := leftNear_open_of_neg B f d q hqNeg
          have heqv :
              Relation.EqvGen (ElementaryGlue B)
                (rawCapTriangle B f (NextDart B f d)
                  (leftNear B f d q))
                (rawCapTriangle B f d (rightNear B f d p)) :=
            by simp only [seamMap, hp0, hq0, ↓reduceIte, capTriangleMap, quotientMap] at h; exact Quotient.exact h.symm
          have hraw :=
            PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
              B f (NextDart B f d) (leftNear B f d q) hqOpen heqv
          have hpRightX : 0 < (rightNear B f d p).1 0 := by
            simpa [rightNear, hpZero] using
              p.2.2.2.2.2.2.2.1
          have hqLeftX : (leftNear B f d q).1 0 < 0 := by
            simpa [leftNear, min_eq_left hqNeg.le] using
              q.2.2.2.2.2.2.2.2
          have hx := congrArg (rawCapCoordZero B) hraw
          simp only [rawCapCoordZero, rawCapTriangle] at hx
          linarith
        · have hqZero : q.1.2 = 0 := by linarith
          have hq0 : 0 ≤ q.1.2 := hqZero.ge
          have hquot :
              quotientMap B
                  (rawCapTriangle B f d (rightNear B f d p)) =
                quotientMap B
                  (rawCapTriangle B f d (rightNear B f d q)) := by
            simpa [seamMap, hp0, hq0, capTriangleMap, quotientMap, SurfaceSetoid] using h
          have heqv :
              Relation.EqvGen (ElementaryGlue B)
                (rawCapTriangle B f d (rightNear B f d p))
                (rawCapTriangle B f d (rightNear B f d q)) :=
            Quotient.exact hquot
          rcases
              PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
                B heqv hpExc with heq | hstep
          · have hright : rightNear B f d p = rightNear B f d q :=
              rawCapFixed_injective B f d heq
            exact eq_of_rightNear_eq B f d hp0 hq0 hright
          · let tp : CapMetricGluing.LegParam (capRadius B f) :=
              ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
            let tq : CapMetricGluing.LegParam (capRadius B f) :=
              ⟨q.1.1, q.2.1.le, q.2.2.1.le⟩
            have hcp := rightNear_eq_faceRightLeg B f d p hpZero
            have hcq := rightNear_eq_faceRightLeg B f d q hqZero
            let j : PolygonalGlueClosed.GlueIndex B :=
              Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)))
            have ht :
                PolygonalGlueClosed.IsInteriorParam
                  (j := j) tp := by
              simpa [j, tp, PolygonalGlueClosed.IsInteriorParam,
                PolygonalGlueClosed.glueLength] using
                And.intro p.2.1 p.2.2.1
            have hs :
                rawCapTriangle B f d (rightNear B f d p) =
                  PolygonalGlueClosed.glueSide B j false tp := by
              rw [hcp]
              rfl
            have hpartner :=
              PolygonalGlueBounded.eq_partner_of_symmStep_glueSide
                B j tp false ht (hs ▸ hpExc) (hs ▸ hstep)
            have hne :=
              PolygonalGlueIncidence.rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior
                B (f := f) (f' := f) (d := d)
                (k := NextDart B f d) (t := tq) (u := tp)
                (And.intro q.2.1 q.2.2.1)
                (And.intro p.2.1 p.2.2.1)
            exfalso
            apply hne
            calc
              rawCapTriangle B f d
                    (CapMetricGluing.faceRightLeg B f d tq) =
                  rawCapTriangle B f d (rightNear B f d q) := by
                    rw [hcq]
              _ = rawCapTriangle B f (NextDart B f d)
                    (CapMetricGluing.faceLeftLeg B f
                      (NextDart B f d) tp) := by
                    simpa [j, PolygonalGlueClosed.glueSide,
                      PolygonalGlueClosed.glueLeft,
                      PolygonalGlueClosed.glueRight] using hpartner

/-- Signed radial-cap collar with the finite cone-point saturation
removed. -/
abbrev OffExceptionalDomain
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  {p : SeamDomain B f d //
    rawCapTriangle B f d (rightNear B f d p) ∉
      PolygonalGlueBounded.glueExceptionalSet B}

private theorem continuous_rawRightNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (fun p : SeamDomain B f d =>
      rawCapTriangle B f d (rightNear B f d p)) := by
  exact continuous_inr.comp
    (continuous_inr.comp
      (continuous_inl.comp
        (continuous_sigmaMk.comp
          (continuous_sigmaMk.comp
            (continuous_rightNear B f d)))))

theorem isOpen_offExceptional
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    IsOpen
      {p : SeamDomain B f d |
        rawCapTriangle B f d (rightNear B f d p) ∉
          PolygonalGlueBounded.glueExceptionalSet B} := by
  exact
    ((PolygonalGlueBounded.glueExceptionalSet_finite B).isClosed.preimage
      (continuous_rawRightNear B f d)).isOpen_compl

/-- Restriction of the radial seam map to its non-cone part. -/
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

/-- Standard complex signed coordinates on the radial seam domain. -/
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

/-- Conjugated signed coordinates on a cap--cap seam.

The cap triangles are listed in the positive boundary order.  Consequently,
ordinary signed normal coordinates have the opposite orientation from their
Euclidean triangle coordinates.  Conjugating the signed coordinate makes all
cap--cap changes of coordinates complex affine. -/
noncomputable def offExceptionalConjCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    OffExceptionalDomain B f d → ℂ :=
  fun p => Complex.conjCLE (offExceptionalCoord B f d p)

theorem offExceptionalConjCoord_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (offExceptionalConjCoord B f d) := by
  exact
    Complex.conjCLE.toHomeomorph.isOpenEmbedding.comp
      (offExceptionalCoord_isOpenEmbedding B f d)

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

private theorem faceRightFunctional_nonneg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f d) :
    0 ≤
      IsoscelesCapTriangle.height
          (capRadius B f) (faceStepLength B d) *
            (faceStepLength B d / 2 - q.1 0) -
        (faceStepLength B d / 2) * q.1 1 := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos
      (capRadius_pos B f) (faceStepLength_pos B d).le
      (faceStepLength_lt_two_capRadius B f d)
  have hS : 0 < S := faceStepLength_pos B d
  apply
    (convexHull_min
      (𝕜 := ℝ)
      (t := {z : IsoscelesCapTriangle.EuclideanPlane |
        0 ≤ H * (S / 2 - z 0) - (S / 2) * z 1}) ?_ ?_)
      q.2
  · intro z hz
    simp only [CapMetricGluing.vertexSet,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    all_goals
      simp [H, S, R, IsoscelesCapTriangle.toEuclidean,
        IsoscelesCapTriangle.leftBase,
        IsoscelesCapTriangle.rightBase,
        IsoscelesCapTriangle.apex] <;>
        ring_nf <;> nlinarith [mul_pos hH hS]
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    change 0 ≤
      H * (S / 2 - (a * x 0 + b * y 0)) -
        (S / 2) * (a * x 1 + b * y 1)
    have hax := mul_nonneg ha hx
    have hby := mul_nonneg hb hy
    have heq :
        H * (S / 2 - (a * x 0 + b * y 0)) -
              (S / 2) * (a * x 1 + b * y 1) =
            a * (H * (S / 2 - x 0) - (S / 2) * x 1) +
              b * (H * (S / 2 - y 0) - (S / 2) * y 1) := by
      linear_combination -(H * S / 2) * hab
    rw [heq]
    exact add_nonneg hax hby

private theorem faceLeftFunctional_nonneg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f d) :
    0 ≤
      IsoscelesCapTriangle.height
          (capRadius B f) (faceStepLength B d) *
            (q.1 0 + faceStepLength B d / 2) -
        (faceStepLength B d / 2) * q.1 1 := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos
      (capRadius_pos B f) (faceStepLength_pos B d).le
      (faceStepLength_lt_two_capRadius B f d)
  have hS : 0 < S := faceStepLength_pos B d
  apply
    (convexHull_min
      (𝕜 := ℝ)
      (t := {z : IsoscelesCapTriangle.EuclideanPlane |
        0 ≤ H * (z 0 + S / 2) - (S / 2) * z 1}) ?_ ?_)
      q.2
  · intro z hz
    simp only [CapMetricGluing.vertexSet,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    all_goals
      simp [H, S, R, IsoscelesCapTriangle.toEuclidean,
        IsoscelesCapTriangle.leftBase,
        IsoscelesCapTriangle.rightBase,
        IsoscelesCapTriangle.apex] <;>
        ring_nf <;> nlinarith [mul_pos hH hS]
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    change 0 ≤
      H * (a * x 0 + b * y 0 + S / 2) -
        (S / 2) * (a * x 1 + b * y 1)
    have hax := mul_nonneg ha hx
    have hby := mul_nonneg hb hy
    have heq :
        H * (a * x 0 + b * y 0 + S / 2) -
              (S / 2) * (a * x 1 + b * y 1) =
            a * (H * (x 0 + S / 2) - (S / 2) * x 1) +
              b * (H * (y 0 + S / 2) - (S / 2) * y 1) := by
      linear_combination -(H * S / 2) * hab
    rw [heq]
    exact add_nonneg hax hby

/-- Signed radial coordinate read from the current closed triangle. -/
noncomputable def rightSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f d) : ℝ × ℝ :=
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  (S * q.1 0 / (2 * R) - H * (q.1 1 - H) / R,
    (H * (S / 2 - q.1 0) - (S / 2) * q.1 1) / R)

theorem continuous_rightSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (rightSignedCoord B f d) := by
  unfold rightSignedCoord
  fun_prop

/-- Signed radial coordinate read from the successor closed triangle. -/
noncomputable def leftSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f (NextDart B f d)) :
    ℝ × ℝ :=
  let k := NextDart B f d
  let R := capRadius B f
  let S := faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  (-S * q.1 0 / (2 * R) - H * (q.1 1 - H) / R,
    -(H * (q.1 0 + S / 2) - (S / 2) * q.1 1) / R)

theorem continuous_leftSignedCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (leftSignedCoord B f d) := by
  unfold leftSignedCoord
  fun_prop

private theorem rightSignedCoord_rightNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : 0 ≤ p.1.2) :
    rightSignedCoord B f d (rightNear B f d p) = p.1 := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR
      (faceStepLength_pos B d).le
      (faceStepLength_lt_two_capRadius B f d)
  apply Prod.ext
  ·
    simp only [rightSignedCoord, rightNear, rightNormalPoint,
      max_eq_left hp, Matrix.cons_val_zero, Matrix.cons_val_one]
    change
      S * (p.1.1 * S / (2 * R) - p.1.2 * H / R) /
              (2 * R) -
            H *
                (H * (1 - p.1.1 / R) -
                    p.1.2 * S / (2 * R) -
                  H) /
              R =
        p.1.1
    field_simp [ne_of_gt hR] at hHsq ⊢
    linear_combination p.1.1 * hHsq
  ·
    simp only [rightSignedCoord, rightNear, rightNormalPoint,
      max_eq_left hp, Matrix.cons_val_zero, Matrix.cons_val_one]
    change
      (H *
              (S / 2 -
                (p.1.1 * S / (2 * R) - p.1.2 * H / R)) -
            (S / 2) *
              (H * (1 - p.1.1 / R) -
                p.1.2 * S / (2 * R))) /
          R =
        p.1.2
    field_simp [ne_of_gt hR] at hHsq ⊢
    linear_combination p.1.2 * hHsq

private theorem leftSignedCoord_leftNear
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 ≤ 0) :
    leftSignedCoord B f d (leftNear B f d p) = p.1 := by
  let k := NextDart B f d
  let R := capRadius B f
  let S := faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR
      (faceStepLength_pos B k).le
      (faceStepLength_lt_two_capRadius B f k)
  apply Prod.ext
  ·
    simp only [leftSignedCoord, leftNear, leftNormalPoint,
      min_eq_left hp, Matrix.cons_val_zero, Matrix.cons_val_one]
    change
      -S *
              (-p.1.1 * S / (2 * R) - p.1.2 * H / R) /
              (2 * R) -
            H *
                (H * (1 - p.1.1 / R) +
                    p.1.2 * S / (2 * R) -
                  H) /
              R =
        p.1.1
    field_simp [ne_of_gt hR] at hHsq ⊢
    linear_combination p.1.1 * hHsq
  ·
    simp only [leftSignedCoord, leftNear, leftNormalPoint,
      min_eq_left hp, Matrix.cons_val_zero, Matrix.cons_val_one]
    change
      -(H *
                (-p.1.1 * S / (2 * R) -
                    p.1.2 * H / R +
                  S / 2) -
              (S / 2) *
                (H * (1 - p.1.1 / R) +
                  p.1.2 * S / (2 * R))) /
          R =
        p.1.2
    field_simp [ne_of_gt hR] at hHsq ⊢
    linear_combination p.1.2 * hHsq

private theorem rightSignedCoord_snd_nonneg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f d) :
    0 ≤ (rightSignedCoord B f d q).2 := by
  unfold rightSignedCoord
  dsimp only
  exact div_nonneg
    (faceRightFunctional_nonneg B f d q)
    (capRadius_pos B f).le

private theorem leftSignedCoord_snd_nonpos
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : CapMetricGluing.FaceTriangle B f (NextDart B f d)) :
    (leftSignedCoord B f d q).2 ≤ 0 := by
  unfold leftSignedCoord
  dsimp only
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr
      (faceLeftFunctional_nonneg B f (NextDart B f d) q))
    (capRadius_pos B f).le

private theorem rightSignedCoord_injective
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Function.Injective (rightSignedCoord B f d) := by
  intro p q h
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR
      (faceStepLength_pos B d).le
      (faceStepLength_lt_two_capRadius B f d)
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [rightSignedCoord] at hx hy
  change
    S * p.1 0 / (2 * R) - H * (p.1 1 - H) / R =
      S * q.1 0 / (2 * R) - H * (q.1 1 - H) / R at hx
  change
    (H * (S / 2 - p.1 0) - (S / 2) * p.1 1) / R =
      (H * (S / 2 - q.1 0) - (S / 2) * q.1 1) / R at hy
  field_simp [ne_of_gt hR] at hHsq hx hy
  have hdet : 0 < S ^ 2 + 4 * H ^ 2 := by
    nlinarith [sq_pos_of_pos hR]
  have hxprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1 0 - q.1 0) = 0 := by
    linear_combination S * hx - 2 * H * hy
  have hyprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1 1 - q.1 1) = 0 := by
    linear_combination -2 * H * hx - S * hy
  have hxeq : p.1 0 = q.1 0 := by
    have hz := (mul_eq_zero.mp hxprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp hz
  have hyeq : p.1 1 = q.1 1 := by
    have hz := (mul_eq_zero.mp hyprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp hz
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hxeq
  · exact hyeq

private theorem leftSignedCoord_injective
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Function.Injective (leftSignedCoord B f d) := by
  intro p q h
  let k := NextDart B f d
  let R := capRadius B f
  let S := faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  have hR : 0 < R := capRadius_pos B f
  have hHsq : H ^ 2 = R ^ 2 - (S / 2) ^ 2 :=
    IsoscelesCapTriangle.height_sq hR
      (faceStepLength_pos B k).le
      (faceStepLength_lt_two_capRadius B f k)
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [leftSignedCoord] at hx hy
  change
    -S * p.1 0 / (2 * R) - H * (p.1 1 - H) / R =
      -S * q.1 0 / (2 * R) - H * (q.1 1 - H) / R at hx
  change
    -(H * (p.1 0 + S / 2) - (S / 2) * p.1 1) / R =
      -(H * (q.1 0 + S / 2) - (S / 2) * q.1 1) / R at hy
  field_simp [ne_of_gt hR] at hHsq hx hy
  have hdet : 0 < S ^ 2 + 4 * H ^ 2 := by
    nlinarith [sq_pos_of_pos hR]
  have hxprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1 0 - q.1 0) = 0 := by
    linear_combination -S * hx - 2 * H * hy
  have hyprod :
      (S ^ 2 + 4 * H ^ 2) * (p.1 1 - q.1 1) = 0 := by
    linear_combination -2 * H * hx + S * hy
  have hxeq : p.1 0 = q.1 0 := by
    have hz := (mul_eq_zero.mp hxprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp hz
  have hyeq : p.1 1 = q.1 1 := by
    have hz := (mul_eq_zero.mp hyprod).resolve_left (ne_of_gt hdet)
    exact sub_eq_zero.mp hz
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hxeq
  · exact hyeq

def rightCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) :
    Set (CapMetricGluing.FaceTriangle B f d) :=
  {q | rightSignedCoord B f d q ∈ realImage B f d s}

theorem isOpen_rightCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)} (hs : IsOpen s) :
    IsOpen (rightCollarSet B f d s) :=
  (isOpen_realImage B f d hs).preimage
    (continuous_rightSignedCoord B f d)

def leftCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) :
    Set (CapMetricGluing.FaceTriangle B f (NextDart B f d)) :=
  {q | leftSignedCoord B f d q ∈ realImage B f d s}

theorem isOpen_leftCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)} (hs : IsOpen s) :
    IsOpen (leftCollarSet B f d s) :=
  (isOpen_realImage B f d hs).preimage
    (continuous_leftSignedCoord B f d)

theorem rightNear_mem_rightCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2) :
    rightNear B f d p.1 ∈ rightCollarSet B f d s := by
  change rightSignedCoord B f d (rightNear B f d p.1) ∈
    offExceptionalReal B f d '' s
  exact ⟨p, hp, by
    simpa [offExceptionalReal] using
      (rightSignedCoord_rightNear B f d p.1 hdepth).symm⟩

theorem leftNear_mem_leftCollarSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0) :
    leftNear B f d p.1 ∈ leftCollarSet B f d s := by
  change leftSignedCoord B f d (leftNear B f d p.1) ∈
    offExceptionalReal B f d '' s
  exact ⟨p, hp, by
    simpa [offExceptionalReal] using
      (leftSignedCoord_leftNear B f d p.1 hdepth).symm⟩

theorem mem_rightCollarSet_iff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (q : CapMetricGluing.FaceTriangle B f d) :
    q ∈ rightCollarSet B f d s ↔
      ∃ p : OffExceptionalDomain B f d,
        p ∈ s ∧ 0 ≤ p.1.1.2 ∧ rightNear B f d p.1 = q := by
  constructor
  · rintro ⟨p, hp, hcoord⟩
    have hy := congrArg Prod.snd hcoord
    have hdepth : 0 ≤ p.1.1.2 := by
      change 0 ≤ (offExceptionalReal B f d p).2
      rw [hcoord]
      exact rightSignedCoord_snd_nonneg B f d q
    refine ⟨p, hp, hdepth, ?_⟩
    apply rightSignedCoord_injective B f d
    rw [rightSignedCoord_rightNear B f d p.1 hdepth]
    simpa [offExceptionalReal] using hcoord
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact rightNear_mem_rightCollarSet B f d p hp hdepth

theorem mem_leftCollarSet_iff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (q : CapMetricGluing.FaceTriangle B f (NextDart B f d)) :
    q ∈ leftCollarSet B f d s ↔
      ∃ p : OffExceptionalDomain B f d,
        p ∈ s ∧ p.1.1.2 ≤ 0 ∧ leftNear B f d p.1 = q := by
  constructor
  · rintro ⟨p, hp, hcoord⟩
    have hy := congrArg Prod.snd hcoord
    have hdepth : p.1.1.2 ≤ 0 := by
      change (offExceptionalReal B f d p).2 ≤ 0
      rw [hcoord]
      exact leftSignedCoord_snd_nonpos B f d q
    refine ⟨p, hp, hdepth, ?_⟩
    apply leftSignedCoord_injective B f d
    rw [leftSignedCoord_leftNear B f d p.1 hdepth]
    simpa [offExceptionalReal] using hcoord
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact leftNear_mem_leftCollarSet B f d p hp hdepth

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

def rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (s : Set (OffExceptionalDomain B f d)) : Set (RawCell B) :=
  rawCapTriangle B f d '' rightCollarSet B f d s ∪
    rawCapTriangle B f (NextDart B f d) '' leftCollarSet B f d s

theorem isOpen_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)} (hs : IsOpen s) :
    IsOpen (rawSeamSet B f d s) := by
  exact
    ((rawCapFixed_isOpenEmbedding B f d).isOpenMap
      _ (isOpen_rightCollarSet B f d hs)).union
    ((rawCapFixed_isOpenEmbedding B f (NextDart B f d)).isOpenMap
      _ (isOpen_leftCollarSet B f d hs))

theorem zero_raw_representatives
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : SeamDomain B f d) (hp : p.1.2 = 0) :
    ∃ t : PolygonalGlueClosed.GlueParam B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)))),
      PolygonalGlueClosed.IsInteriorParam t ∧
      rawCapTriangle B f d (rightNear B f d p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
          false t ∧
      rawCapTriangle B f (NextDart B f d) (leftNear B f d p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
          true t := by
  let t : CapMetricGluing.LegParam (capRadius B f) :=
    ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [PolygonalGlueClosed.IsInteriorParam,
      PolygonalGlueClosed.glueLength] using
      And.intro p.2.1 p.2.2.1
  · rw [rightNear_eq_faceRightLeg B f d p hp]
    rfl
  · rw [leftNear_eq_faceLeftLeg B f d p hp]
    rfl

private theorem eqvGen_from_right_mem_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f d (rightNear B f d p.1)) x) :
    x ∈ rawSeamSet B f d s := by
  by_cases hpos : 0 < p.1.1.2
  · have hopen := rightNear_open_of_pos B f d p.1 hpos
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
        B f d (rightNear B f d p.1) hopen heq
    rw [hx]
    exact Or.inl
      ⟨rightNear B f d p.1,
        rightNear_mem_rightCollarSet B f d p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, ht, hright, hleft⟩ :=
      zero_raw_representatives B f d p.1 hzero
    rcases
        PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
          B heq p.2 with hx | hx
    · rw [← hx]
      exact Or.inl
        ⟨rightNear B f d p.1,
          rightNear_mem_rightCollarSet B f d p hp hdepth, rfl⟩
    · have hpartner :=
        PolygonalGlueBounded.eq_partner_of_symmStep_glueSide
          B (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
          t false ht (hright ▸ p.2) (hright ▸ hx)
      have hxl :
          x =
            rawCapTriangle B f (NextDart B f d)
              (leftNear B f d p.1) := by
        calc
          x = PolygonalGlueClosed.glueSide B
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
              (!false) t := hpartner
          _ = PolygonalGlueClosed.glueSide B
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
              true t := by simp
          _ = rawCapTriangle B f (NextDart B f d)
              (leftNear B f d p.1) := hleft.symm
      rw [hxl]
      exact Or.inr
        ⟨leftNear B f d p.1,
          leftNear_mem_leftCollarSet B f d p hp hzero.le, rfl⟩

private theorem eqvGen_from_left_mem_rawSeamSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {s : Set (OffExceptionalDomain B f d)}
    (p : OffExceptionalDomain B f d) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f (NextDart B f d)
          (leftNear B f d p.1)) x) :
    x ∈ rawSeamSet B f d s := by
  by_cases hneg : p.1.1.2 < 0
  · have hopen := leftNear_open_of_neg B f d p.1 hneg
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
        B f (NextDart B f d) (leftNear B f d p.1) hopen heq
    rw [hx]
    exact Or.inr
      ⟨leftNear B f d p.1,
        leftNear_mem_leftCollarSet B f d p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, _ht, hright, hleft⟩ :=
      zero_raw_representatives B f d p.1 hzero
    have hglue :
        Relation.EqvGen (ElementaryGlue B)
          (rawCapTriangle B f d (rightNear B f d p.1))
          (rawCapTriangle B f (NextDart B f d)
            (leftNear B f d p.1)) := by
      rw [hright, hleft]
      exact Relation.EqvGen.rel _ _
        ((PolygonalGlueClosed.elementaryGlue_iff_exists_index B).mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))),
            t, rfl, rfl⟩)
    apply eqvGen_from_right_mem_rawSeamSet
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
        (mem_rightCollarSet_iff B f d q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_right_mem_rawSeamSet
        B f d p hp hdepth heq
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_leftCollarSet_iff B f d q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_left_mem_rawSeamSet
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
    · refine
        ⟨rawCapTriangle B f d (rightNear B f d p.1), ?_, ?_⟩
      · exact Or.inl
          ⟨rightNear B f d p.1,
            rightNear_mem_rightCollarSet B f d p hp hdepth, rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, capTriangleMap]
    · have hneg : p.1.1.2 < 0 := lt_of_not_ge hdepth
      refine
        ⟨rawCapTriangle B f (NextDart B f d)
          (leftNear B f d p.1), ?_, ?_⟩
      · exact Or.inr
          ⟨leftNear B f d p.1,
            leftNear_mem_leftCollarSet B f d p hp hneg.le, rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, capTriangleMap]
  · rintro ⟨r, hr, rfl⟩
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_rightCollarSet_iff B f d q).mp hq
      refine ⟨p, hp, ?_⟩
      simp [offExceptionalMap, seamMap, hdepth, capTriangleMap, hpq]
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_leftCollarSet_iff B f d q).mp hq
      refine ⟨p, hp, ?_⟩
      by_cases hneg : p.1.1.2 < 0
      · have hnge : ¬0 ≤ p.1.1.2 := by linarith
        simp [offExceptionalMap, seamMap, hnge, capTriangleMap, hpq]
      · have hzero : p.1.1.2 = 0 := by linarith
        rw [show offExceptionalMap B f d p =
            capTriangleMap B f d (rightNear B f d p.1) by
          simp [offExceptionalMap, seamMap, hzero]]
        rw [← hpq]
        exact quotient_rightNear_eq_leftNear B f d p.1 hzero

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

/-- The non-cone radial cap seam is a genuine open embedding into the
polygonal quotient. -/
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

/-- Every radial cap seam has a positive-depth nonexceptional point. -/
noncomputable instance offExceptionalDomainNonempty
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Nonempty (OffExceptionalDomain B f d) := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  let k := NextDart B f d
  let T := faceStepLength B k
  let K := IsoscelesCapTriangle.height R T
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B d
  have hT : 0 < T := faceStepLength_pos B k
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hS.le
      (faceStepLength_lt_two_capRadius B f d)
  have hK : 0 < K :=
    IsoscelesCapTriangle.height_pos hR hT.le
      (faceStepLength_lt_two_capRadius B f k)
  let p₀ : ℝ × ℝ := (R / 2, 0)
  have hp₀ :
      p₀ ∈ {p : ℝ × ℝ |
        0 < p.1 ∧ p.1 < capRadius B f ∧
          0 < (rightNormalPoint B f d p.1 p.2) 1 ∧
          0 <
            IsoscelesCapTriangle.height
                (capRadius B f) (faceStepLength B d) *
                  ((rightNormalPoint B f d p.1 p.2) 0 +
                    faceStepLength B d / 2) -
              (faceStepLength B d / 2) *
                (rightNormalPoint B f d p.1 p.2) 1 ∧
          0 < (leftNormalPoint B f d p.1 p.2) 1 ∧
          0 <
            IsoscelesCapTriangle.height
                (capRadius B f)
                (faceStepLength B (NextDart B f d)) *
                  (faceStepLength B (NextDart B f d) / 2 -
                    (leftNormalPoint B f d p.1 p.2) 0) -
              (faceStepLength B (NextDart B f d) / 2) *
                (leftNormalPoint B f d p.1 p.2) 1 ∧
          0 < (rightNormalPoint B f d p.1 p.2) 0 ∧
          (leftNormalPoint B f d p.1 p.2) 0 < 0} := by
    dsimp only [p₀]
    simp only [rightNormalPoint, leftNormalPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      zero_div, sub_zero, add_zero, Set.mem_setOf_eq,
      Prod.fst, Prod.snd]
    change
      0 < R / 2 ∧ R / 2 < R ∧
        0 < H * (1 - (R / 2) / R) ∧
        0 <
          H * ((R / 2) * S / (2 * R) + S / 2) -
            (S / 2) * (H * (1 - (R / 2) / R)) ∧
        0 < K * (1 - (R / 2) / R) ∧
        0 <
          K * (T / 2 - (-(R / 2) * T / (2 * R))) -
            (T / 2) * (K * (1 - (R / 2) / R)) ∧
        0 < (R / 2) * S / (2 * R) ∧
        -(R / 2) * T / (2 * R) < 0
    field_simp [ne_of_gt hR]
    constructor
    · nlinarith
    constructor
    · linarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith [mul_pos hR hS]
    · nlinarith [mul_pos hR hT]
  let vertical : ℝ → ℝ × ℝ := fun s => (R / 2, s)
  have hopen :
      IsOpen {s : ℝ | vertical s ∈
        {p : ℝ × ℝ |
          0 < p.1 ∧ p.1 < capRadius B f ∧
            0 < (rightNormalPoint B f d p.1 p.2) 1 ∧
            0 <
              IsoscelesCapTriangle.height
                  (capRadius B f) (faceStepLength B d) *
                    ((rightNormalPoint B f d p.1 p.2) 0 +
                      faceStepLength B d / 2) -
                (faceStepLength B d / 2) *
                  (rightNormalPoint B f d p.1 p.2) 1 ∧
            0 < (leftNormalPoint B f d p.1 p.2) 1 ∧
            0 <
              IsoscelesCapTriangle.height
                  (capRadius B f)
                  (faceStepLength B (NextDart B f d)) *
                    (faceStepLength B (NextDart B f d) / 2 -
                      (leftNormalPoint B f d p.1 p.2) 0) -
                (faceStepLength B (NextDart B f d) / 2) *
                  (leftNormalPoint B f d p.1 p.2) 1 ∧
            0 < (rightNormalPoint B f d p.1 p.2) 0 ∧
            (leftNormalPoint B f d p.1 p.2) 0 < 0}} :=
    (isOpen_seamDomain B f d).preimage (by
      unfold vertical
      fun_prop)
  have hzero :
      (0 : ℝ) ∈ {s : ℝ | vertical s ∈
        {p : ℝ × ℝ |
          0 < p.1 ∧ p.1 < capRadius B f ∧
            0 < (rightNormalPoint B f d p.1 p.2) 1 ∧
            0 <
              IsoscelesCapTriangle.height
                  (capRadius B f) (faceStepLength B d) *
                    ((rightNormalPoint B f d p.1 p.2) 0 +
                      faceStepLength B d / 2) -
                (faceStepLength B d / 2) *
                  (rightNormalPoint B f d p.1 p.2) 1 ∧
            0 < (leftNormalPoint B f d p.1 p.2) 1 ∧
            0 <
              IsoscelesCapTriangle.height
                  (capRadius B f)
                  (faceStepLength B (NextDart B f d)) *
                    (faceStepLength B (NextDart B f d) / 2 -
                      (leftNormalPoint B f d p.1 p.2) 0) -
                (faceStepLength B (NextDart B f d) / 2) *
                  (leftNormalPoint B f d p.1 p.2) 1 ∧
            0 < (rightNormalPoint B f d p.1 p.2) 0 ∧
            (leftNormalPoint B f d p.1 p.2) 0 < 0}} := by
    simpa [vertical, p₀] using hp₀
  obtain ⟨ε, hε, hball⟩ :=
    (Metric.isOpen_iff.1 hopen 0) hzero
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : 0 < ε / 2 := by positivity
    simpa [sub_zero, abs_of_pos this] using
      (show ε / 2 < ε by linarith)
  have hp := hball hhalf
  let ps : SeamDomain B f d :=
    ⟨vertical (ε / 2), hp⟩
  have hpos : 0 < ps.1.2 := by
    change 0 < ε / 2
    positivity
  have hcapOpen :
      PolygonalSurfaceInteriors.InOpenFaceTriangle B f d
        (rightNear B f d ps) :=
    rightNear_open_of_pos B f d ps hpos
  exact ⟨⟨ps,
    openCap_not_exceptional B f d (rightNear B f d ps)
      hcapOpen⟩⟩

/-- Every strict-interior radial cap gluing point outside the finite
exceptional set lies in the range of the signed seam chart. -/
theorem quotient_glueSide_mem_range_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t : PolygonalGlueClosed.GlueParam B
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)))))
    (ht : PolygonalGlueClosed.IsInteriorParam t)
    (hnot :
      PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
          false t ∉
        PolygonalGlueBounded.glueExceptionalSet B) :
    quotientMap B
        (PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
          false t) ∈
      Set.range (offExceptionalMap B f d) := by
  let R := capRadius B f
  let S := faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  let k := NextDart B f d
  let T := faceStepLength B k
  let K := IsoscelesCapTriangle.height R T
  have ht' : 0 < (t : ℝ) ∧ (t : ℝ) < R := by
    simpa [PolygonalGlueClosed.IsInteriorParam,
      PolygonalGlueClosed.glueLength, R] using ht
  have hR : 0 < R := capRadius_pos B f
  have hS : 0 < S := faceStepLength_pos B d
  have hT : 0 < T := faceStepLength_pos B k
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hS.le
      (faceStepLength_lt_two_capRadius B f d)
  have hK : 0 < K :=
    IsoscelesCapTriangle.height_pos hR hT.le
      (faceStepLength_lt_two_capRadius B f k)
  have hp :
      ((t : ℝ), 0) ∈ {p : ℝ × ℝ |
        0 < p.1 ∧ p.1 < capRadius B f ∧
          0 < (rightNormalPoint B f d p.1 p.2) 1 ∧
          0 <
            IsoscelesCapTriangle.height
                (capRadius B f) (faceStepLength B d) *
                  ((rightNormalPoint B f d p.1 p.2) 0 +
                    faceStepLength B d / 2) -
              (faceStepLength B d / 2) *
                (rightNormalPoint B f d p.1 p.2) 1 ∧
          0 < (leftNormalPoint B f d p.1 p.2) 1 ∧
          0 <
            IsoscelesCapTriangle.height
                (capRadius B f)
                (faceStepLength B (NextDart B f d)) *
                  (faceStepLength B (NextDart B f d) / 2 -
                    (leftNormalPoint B f d p.1 p.2) 0) -
              (faceStepLength B (NextDart B f d) / 2) *
                (leftNormalPoint B f d p.1 p.2) 1 ∧
          0 < (rightNormalPoint B f d p.1 p.2) 0 ∧
          (leftNormalPoint B f d p.1 p.2) 0 < 0} := by
    simp only [rightNormalPoint, leftNormalPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      zero_div, sub_zero, add_zero, Set.mem_setOf_eq,
      Prod.fst, Prod.snd]
    change
      0 < (t : ℝ) ∧ (t : ℝ) < R ∧
        0 < H * (1 - (t : ℝ) / R) ∧
        0 <
          H * ((t : ℝ) * S / (2 * R) + S / 2) -
            (S / 2) * (H * (1 - (t : ℝ) / R)) ∧
        0 < K * (1 - (t : ℝ) / R) ∧
        0 <
          K * (T / 2 - (-(t : ℝ) * T / (2 * R))) -
            (T / 2) * (K * (1 - (t : ℝ) / R)) ∧
        0 < (t : ℝ) * S / (2 * R) ∧
        -(t : ℝ) * T / (2 * R) < 0
    field_simp [ne_of_gt hR]
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith [mul_pos (mul_pos hH hS) ht'.1]
    constructor
    · nlinarith
    constructor
    · nlinarith [mul_pos (mul_pos hK hT) ht'.1]
    constructor
    · nlinarith [mul_pos hR hS, mul_pos ht'.1 hS]
    · nlinarith [mul_pos hR hT, mul_pos ht'.1 hT]
  let p : SeamDomain B f d := ⟨((t : ℝ), 0), hp⟩
  have hraw :
      rawCapTriangle B f d (rightNear B f d p) =
        PolygonalGlueClosed.glueSide B
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
          false t := by
    rw [rightNear_eq_faceRightLeg B f d p (by rfl)]
    rfl
  let q : OffExceptionalDomain B f d := ⟨p, hraw ▸ hnot⟩
  refine ⟨q, ?_⟩
  change seamMap B f d p =
    quotientMap B
      (PolygonalGlueClosed.glueSide B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
        false t)
  rw [← hraw]
  simp [seamMap, capTriangleMap, p]

end PolygonalCapSeam
end SdpBounds
