import SdpBounds.Proofs.CapCombinatorics
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Literal metric gluing of consecutive cap triangles

The cap for a ribbon face is a cyclic fan of isosceles Euclidean
triangles.  This file realizes every fan seam as an actual metric quotient.
Unlike the coordinate pairs used for elementary squared-length
calculations, the cells here live in `EuclideanSpace ℝ (Fin 2)`, so their
metric is the Euclidean metric.
-/

namespace SdpBounds
namespace CapMetricGluing

open Multigraph
open RibbonCellComplex
open RibbonBoundaryGeometry
open IsoscelesCapTriangle

variable {G : Multigraph}

/-- The three vertices of an isosceles cap triangle. -/
noncomputable def vertexSet (R s : ℝ) : Set EuclideanPlane :=
  {toEuclidean (leftBase s),
    toEuclidean (rightBase s),
    toEuclidean (apex R s)}

/-- A closed Euclidean cap triangle. -/
abbrev TriangleCell (R s : ℝ) :=
  {p : EuclideanPlane // p ∈ convexHull ℝ (vertexSet R s)}

instance triangleCellCompactSpace (R s : ℝ) :
    CompactSpace (TriangleCell R s) := by
  apply isCompact_iff_compactSpace.mp
  have hfinite : (vertexSet R s).Finite := by
    simp [vertexSet]
  exact hfinite.isCompact_convexHull ℝ

/-- A closed Euclidean cap triangle is connected, including degenerate
parameter values. -/
instance triangleCellConnectedSpace (R s : ℝ) :
    ConnectedSpace (TriangleCell R s) := by
  apply Subtype.connectedSpace
  constructor
  · refine ⟨toEuclidean (leftBase s), ?_⟩
    apply subset_convexHull ℝ
    exact Set.mem_insert _ _
  · exact (convex_convexHull ℝ (vertexSet R s)).isPreconnected

/-- Distance from the fan center along a common-radius leg. -/
abbrev LegParam (R : ℝ) := Set.Icc (0 : ℝ) R

private theorem ratio_mem_unit
    {R : ℝ} (hR : 0 < R) (t : LegParam R) :
    (t : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg t.property.1 hR.le
  · exact (div_le_one hR).2 t.property.2

private theorem leftLegPoint_mem
    {R s : ℝ} (hR : 0 < R) (t : LegParam R) :
    AffineMap.lineMap
        (toEuclidean (apex R s))
        (toEuclidean (leftBase s))
        ((t : ℝ) / R) ∈
      convexHull ℝ (vertexSet R s) := by
  exact
    segment_subset_convexHull
      (s := vertexSet R s)
      (by simp [vertexSet])
      (by simp [vertexSet])
      (lineMap_mem_segment ℝ _ _ (ratio_mem_unit hR t))

private theorem rightLegPoint_mem
    {R s : ℝ} (hR : 0 < R) (t : LegParam R) :
    AffineMap.lineMap
        (toEuclidean (apex R s))
        (toEuclidean (rightBase s))
        ((t : ℝ) / R) ∈
      convexHull ℝ (vertexSet R s) := by
  exact
    segment_subset_convexHull
      (s := vertexSet R s)
      (by simp [vertexSet])
      (by simp [vertexSet])
      (lineMap_mem_segment ℝ _ _ (ratio_mem_unit hR t))

/-- The left common-radius leg, parameterized by Euclidean arclength from
the fan center. -/
noncomputable def leftLeg
    {R s : ℝ} (hR : 0 < R) :
    LegParam R → TriangleCell R s :=
  fun t =>
    ⟨AffineMap.lineMap
        (toEuclidean (apex R s))
        (toEuclidean (leftBase s))
        ((t : ℝ) / R),
      leftLegPoint_mem hR t⟩

/-- The right common-radius leg, with the same arclength convention. -/
noncomputable def rightLeg
    {R s : ℝ} (hR : 0 < R) :
    LegParam R → TriangleCell R s :=
  fun t =>
    ⟨AffineMap.lineMap
        (toEuclidean (apex R s))
        (toEuclidean (rightBase s))
        ((t : ℝ) / R),
      rightLegPoint_mem hR t⟩

private theorem norm_rightBase_sub_apex
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (htri : s < 2 * R) :
    ‖toEuclidean (rightBase s) -
        toEuclidean (apex R s)‖ = R := by
  have hsq :
      ‖toEuclidean (rightBase s) -
          toEuclidean (apex R s)‖ ^ 2 = R ^ 2 := by
    rw [normSq_toEuclidean_sub]
    exact sqLength_right_apex hR hs htri
  nlinarith [norm_nonneg
    (toEuclidean (rightBase s) - toEuclidean (apex R s))]

private theorem norm_leftBase_sub_apex
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (htri : s < 2 * R) :
    ‖toEuclidean (leftBase s) -
        toEuclidean (apex R s)‖ = R := by
  have hsq :
      ‖toEuclidean (leftBase s) -
          toEuclidean (apex R s)‖ ^ 2 = R ^ 2 := by
    rw [normSq_toEuclidean_sub]
    exact sqLength_left_apex hR hs htri
  nlinarith [norm_nonneg
    (toEuclidean (leftBase s) - toEuclidean (apex R s))]

private theorem dist_lineMap_leg
    {R : ℝ} (hR : 0 < R) {a b : EuclideanPlane}
    (hab : ‖b - a‖ = R) (u v : LegParam R) :
    dist (AffineMap.lineMap a b ((u : ℝ) / R))
        (AffineMap.lineMap a b ((v : ℝ) / R)) =
      dist (u : ℝ) (v : ℝ) := by
  rw [dist_eq_norm, dist_eq_norm]
  simp only [AffineMap.lineMap_apply_module']
  rw [show
    (↑u / R) • (b - a) + a -
        ((↑v / R) • (b - a) + a) =
      ((↑u - ↑v) / R) • (b - a) by module]
  rw [norm_smul, hab, Real.norm_eq_abs, abs_div,
    abs_of_pos hR]
  field_simp [ne_of_gt hR]
  simp [Real.norm_eq_abs]

theorem leftLeg_isometry
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (htri : s < 2 * R) :
    Isometry (leftLeg (s := s) hR) := by
  apply Isometry.of_dist_eq
  intro u v
  exact dist_lineMap_leg hR
    (norm_leftBase_sub_apex hR hs htri) u v

theorem rightLeg_isometry
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (htri : s < 2 * R) :
    Isometry (rightLeg (s := s) hR) := by
  apply Isometry.of_dist_eq
  intro u v
  exact dist_lineMap_leg hR
    (norm_rightBase_sub_apex hR hs htri) u v

/-- Triangle cell belonging to one face dart of the ribbon blueprint. -/
abbrev FaceTriangle
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  TriangleCell (capRadius B f) (faceStepLength B d)

/-- Literal right leg of one face triangle. -/
noncomputable def faceRightLeg
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    LegParam (capRadius B f) → FaceTriangle B f d :=
  rightLeg (capRadius_pos B f)

/-- Literal left leg of one face triangle. -/
noncomputable def faceLeftLeg
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    LegParam (capRadius B f) → FaceTriangle B f d :=
  leftLeg (capRadius_pos B f)

theorem faceRightLeg_isometry
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Isometry (faceRightLeg B f d) :=
  rightLeg_isometry
    (capRadius_pos B f)
    (faceStepLength_pos B d).le
    (faceStepLength_lt_two_capRadius B f d)

theorem faceLeftLeg_isometry
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Isometry (faceLeftLeg B f d) :=
  leftLeg_isometry
    (capRadius_pos B f)
    (faceStepLength_pos B d).le
    (faceStepLength_lt_two_capRadius B f d)

noncomputable local instance legParamNonempty
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face) :
    Nonempty (LegParam (capRadius B f)) :=
  Set.nonempty_Icc_subtype (capRadius_pos B f).le

/-- The actual metric quotient joining the right leg of a cap triangle to
the left leg of its cyclic successor. -/
abbrev SuccessorSeam
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  Metric.GlueSpace
    (faceRightLeg_isometry B f d)
    (faceLeftLeg_isometry B f
      (CapCombinatorics.successor B.rotationSystem f d))

/-- In the seam quotient, equal arclength parameters on the paired legs
are literally equal points. -/
theorem successorSeam_commutes
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Metric.toGlueL
          (faceRightLeg_isometry B f d)
          (faceLeftLeg_isometry B f
            (CapCombinatorics.successor B.rotationSystem f d)) ∘
        faceRightLeg B f d =
      Metric.toGlueR
          (faceRightLeg_isometry B f d)
          (faceLeftLeg_isometry B f
            (CapCombinatorics.successor B.rotationSystem f d)) ∘
        faceLeftLeg B f
          (CapCombinatorics.successor B.rotationSystem f d) :=
  Metric.toGlue_commute _ _

end CapMetricGluing
end SdpBounds
