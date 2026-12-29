import SdpBounds.Proofs.CellIntegralAlgebra
import SdpBounds.Proofs.PolygonalSurfaceComponents

/-!
# Vanishing period of a polygonal face-cap boundary

Each cap is a cyclic fan of convex Euclidean triangles.  On one triangle,
the base integral is the right radial-leg integral minus the left
radial-leg integral.  Consecutive radial legs are literally the same path
in the quotient.  Summing over the finite face orbit therefore telescopes,
and the total integral along all cap bases is zero.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval BigOperators

namespace SdpBounds
namespace PolygonalCapBoundaryPeriod

open Jacobians
open CellIntegralAlgebra
open Multigraph
open PathPrimitiveAlgebra
open PolygonalCellPaths
open PolygonalSurfaceComponents
open PolygonalSurfaceQuotient
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

noncomputable def legZero
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face) :
    CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f) :=
  ⟨0, by
    exact ⟨le_rfl,
      (RibbonBoundaryGeometry.capRadius_pos B f).le⟩⟩

noncomputable def legEnd
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face) :
    CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f) :=
  ⟨RibbonBoundaryGeometry.capRadius B f, by
    exact ⟨(RibbonBoundaryGeometry.capRadius_pos B f).le, le_rfl⟩⟩

/-- A cap-triangle point restricted to its rotation-system component. -/
noncomputable def componentCapPoint
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (p : CapMetricGluing.FaceTriangle B f d) :
    ComponentSurface B c :=
  ⟨capTriangleMap B f d p, by simpa using hd⟩

theorem continuous_componentCapMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    Continuous (componentCapPoint B c f d hd) :=
  Continuous.subtype_mk
    (continuous_capTriangleMap B f d) _

theorem successor_component
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    B.rotationSystem.componentOf
        (G.dartVertex
          (CapCombinatorics.successor
            B.rotationSystem f d : G.Dart)) = c :=
  (componentOf_facePerm B.rotationSystem d).trans hd

/-- The three distinguished points of a cap triangle, chosen from the
literal radial-leg parameterizations. -/
noncomputable def apexPoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    CapMetricGluing.FaceTriangle B f d :=
  CapMetricGluing.faceLeftLeg B f d (legZero B f)

noncomputable def leftPoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    CapMetricGluing.FaceTriangle B f d :=
  CapMetricGluing.faceLeftLeg B f d (legEnd B f)

noncomputable def rightPoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    CapMetricGluing.FaceTriangle B f d :=
  CapMetricGluing.faceRightLeg B f d (legEnd B f)

theorem apexPoint_eq_rightLeg_zero
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    apexPoint B f d =
      CapMetricGluing.faceRightLeg B f d (legZero B f) := by
  apply Subtype.ext
  simp [apexPoint, CapMetricGluing.faceLeftLeg,
    CapMetricGluing.faceRightLeg, CapMetricGluing.leftLeg,
    CapMetricGluing.rightLeg, legZero]

/-- Affine path along the common leg-parameter interval. -/
noncomputable def legParameterPath
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face) :
    Path (legZero B f) (legEnd B f) :=
  convexPath (convex_Icc (0 : ℝ)
    (RibbonBoundaryGeometry.capRadius B f))
    (legZero B f) (legEnd B f)

/-- Literal left and right radial paths inside one cap triangle. -/
noncomputable def leftLegTrianglePath
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Path (apexPoint B f d) (leftPoint B f d) :=
  (legParameterPath B f).map
    (CapMetricGluing.faceLeftLeg_isometry B f d).continuous

noncomputable def rightLegTrianglePath
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Path (apexPoint B f d) (rightPoint B f d) :=
  ((legParameterPath B f).map
    (CapMetricGluing.faceRightLeg_isometry B f d).continuous).cast
      (apexPoint_eq_rightLeg_zero B f d) rfl

theorem component_apex_eq_successor_apex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    componentCapPoint B c f d hd (apexPoint B f d) =
      componentCapPoint B c f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd)
        (apexPoint B f
          (CapCombinatorics.successor B.rotationSystem f d)) := by
  apply Subtype.ext
  rw [apexPoint_eq_rightLeg_zero B f d]
  exact PolygonalSurfaceQuotient.cap_seam_eq B f d (legZero B f)

theorem component_right_eq_successor_left
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    componentCapPoint B c f d hd (rightPoint B f d) =
      componentCapPoint B c f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd)
        (leftPoint B f
          (CapCombinatorics.successor B.rotationSystem f d)) := by
  apply Subtype.ext
  exact PolygonalSurfaceQuotient.cap_seam_eq B f d (legEnd B f)

/-- The two radial paths paired by a cap seam are literally equal after
mapping to the component quotient. -/
theorem mapped_rightLeg_eq_successor_leftLeg
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (rightLegTrianglePath B f d).map
        (continuous_componentCapMap B c f d hd) =
      ((leftLegTrianglePath B f
        (CapCombinatorics.successor B.rotationSystem f d)).map
        (continuous_componentCapMap B c f
          (CapCombinatorics.successor B.rotationSystem f d)
          (successor_component B c f d hd))).cast
        (component_apex_eq_successor_apex B c f d hd)
        (component_right_eq_successor_left B c f d hd) := by
  ext t
  simp only [Path.cast_coe]
  exact PolygonalSurfaceQuotient.cap_seam_eq B f d
    (legParameterPath B f t)

/-! ## Subdivision of a triangle base -/

/-- A point at arclength `u` on the complete cap-triangle base. -/
noncomputable def basePoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (u : Set.Icc (0 : ℝ)
      (RibbonBoundaryGeometry.faceStepLength B d)) :
    CapMetricGluing.FaceTriangle B f d :=
  ⟨AffineMap.lineMap
      (IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.leftBase
          (RibbonBoundaryGeometry.faceStepLength B d)))
      (IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.rightBase
          (RibbonBoundaryGeometry.faceStepLength B d)))
      ((u : ℝ) /
        RibbonBoundaryGeometry.faceStepLength B d), by
    have hu :
        (u : ℝ) /
            RibbonBoundaryGeometry.faceStepLength B d ∈
          Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg u.property.1
          (RibbonBoundaryGeometry.faceStepLength_pos B d).le
      · exact
          (div_le_one
            (RibbonBoundaryGeometry.faceStepLength_pos B d)).2
            u.property.2
    exact
      segment_subset_convexHull
        (s := CapMetricGluing.vertexSet
          (RibbonBoundaryGeometry.capRadius B f)
          (RibbonBoundaryGeometry.faceStepLength B d))
        (by simp [CapMetricGluing.vertexSet])
        (by simp [CapMetricGluing.vertexSet])
        (lineMap_mem_segment ℝ _ _ hu)⟩

noncomputable def segmentStartParam
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) :
    Set.Icc (0 : ℝ)
      (RibbonBoundaryGeometry.faceStepLength B d) :=
  ⟨segmentOffset B d i,
    segmentOffset_nonneg B d i,
    (le_add_of_nonneg_right
      (segmentLength_nonneg B d i)).trans
        (segmentOffset_add_length_le B d i)⟩

noncomputable def segmentEndParam
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) :
    Set.Icc (0 : ℝ)
      (RibbonBoundaryGeometry.faceStepLength B d) :=
  ⟨segmentOffset B d i + segmentLength B d i,
    add_nonneg (segmentOffset_nonneg B d i)
      (segmentLength_nonneg B d i),
    segmentOffset_add_length_le B d i⟩

noncomputable def segmentZero
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) :
    SegmentParam B d i :=
  ⟨0, by exact ⟨le_rfl, segmentLength_nonneg B d i⟩⟩

noncomputable def segmentEnd
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) :
    SegmentParam B d i :=
  ⟨segmentLength B d i,
    by exact ⟨segmentLength_nonneg B d i, le_rfl⟩⟩

theorem capBaseSegment_zero_eq_basePoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : Fin 6) :
    capBaseSegment B f d i (segmentZero B d i) =
      basePoint B f d (segmentStartParam B d i) := by
  apply Subtype.ext
  simp [capBaseSegment, basePoint, segmentZero, segmentStartParam]

theorem capBaseSegment_end_eq_basePoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : Fin 6) :
    capBaseSegment B f d i (segmentEnd B d i) =
      basePoint B f d (segmentEndParam B d i) := by
  apply Subtype.ext
  rfl

theorem basePoint_zero_eq_leftPoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    basePoint B f d
        ⟨0, by exact
          ⟨le_rfl,
            (RibbonBoundaryGeometry.faceStepLength_pos B d).le⟩⟩ =
      leftPoint B f d := by
  apply Subtype.ext
  ext k
  fin_cases k <;>
    simp [basePoint, leftPoint, CapMetricGluing.faceLeftLeg,
      CapMetricGluing.leftLeg, legEnd, AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex] <;>
    field_simp [
      ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f),
      ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B d)] <;>
    ring

theorem basePoint_end_eq_rightPoint
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    basePoint B f d
        ⟨RibbonBoundaryGeometry.faceStepLength B d,
          by exact
            ⟨(RibbonBoundaryGeometry.faceStepLength_pos B d).le,
              le_rfl⟩⟩ =
      rightPoint B f d := by
  apply Subtype.ext
  ext k
  fin_cases k <;>
    simp [basePoint, rightPoint, CapMetricGluing.faceRightLeg,
      CapMetricGluing.rightLeg, legEnd,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex] <;>
    field_simp [
      ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f),
      ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B d)] <;>
    ring

theorem segmentEndParam_eq_next
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 5) :
    segmentEndParam B d i.castSucc =
      segmentStartParam B d i.succ := by
  apply Subtype.ext
  fin_cases i <;>
    simp [segmentEndParam, segmentStartParam, segmentOffset,
      Fin.ext_iff] <;> ring

theorem segmentStartParam_zero
    (B : RibbonBlueprint G) (d : G.Dart) :
    segmentStartParam B d 0 =
      ⟨0, by exact
        ⟨le_rfl,
          (RibbonBoundaryGeometry.faceStepLength_pos B d).le⟩⟩ := by
  apply Subtype.ext
  simp [segmentStartParam, segmentOffset]

theorem segmentEndParam_last
    (B : RibbonBlueprint G) (d : G.Dart) :
    segmentEndParam B d 5 =
      ⟨RibbonBoundaryGeometry.faceStepLength B d,
        by exact
          ⟨(RibbonBoundaryGeometry.faceStepLength_pos B d).le,
            le_rfl⟩⟩ := by
  apply Subtype.ext
  simp [segmentEndParam, segmentOffset, Fin.ext_iff,
    ← sum_segmentLength B d, Fin.sum_univ_succ]
  ring

section Period

variable
    {B : RibbonBlueprint G}
    {c : B.rotationSystem.Component}
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]

/-- Base integral of one cap triangle. -/
noncomputable def baseIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  cellIntegral η
    (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (leftPoint B f d) (rightPoint B f d)

/-- Integral along one of the six marked cap-base subintervals. -/
noncomputable def baseSegmentIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) : ℂ :=
  cellIntegral η
    (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (capBaseSegment B f d i (segmentZero B d i))
    (capBaseSegment B f d i (segmentEnd B d i))

/-- Endpoint potential along a complete cap base. -/
noncomputable def basePotential
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (u : Set.Icc (0 : ℝ)
      (RibbonBoundaryGeometry.faceStepLength B d)) : ℂ :=
  cellIntegral η
    (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (leftPoint B f d) (basePoint B f d u)

theorem baseSegmentIntegral_eq_potential_sub
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c)
    (i : Fin 6) :
    baseSegmentIntegral η f d hd i =
      basePotential η f d hd (segmentEndParam B d i) -
        basePotential η f d hd (segmentStartParam B d i) := by
  unfold baseSegmentIntegral basePotential
  rw [capBaseSegment_zero_eq_basePoint,
    capBaseSegment_end_eq_basePoint]
  exact cellIntegral_sub η
    (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (leftPoint B f d)
    (basePoint B f d (segmentStartParam B d i))
    (basePoint B f d (segmentEndParam B d i))

/-- The six marked base intervals telescope to the complete triangle-base
integral. -/
theorem sum_baseSegmentIntegral_eq_baseIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (∑ i : Fin 6, baseSegmentIntegral η f d hd i) =
      baseIntegral η f d hd := by
  simp [Fin.sum_univ_succ,
    baseSegmentIntegral_eq_potential_sub η f d hd]
  have h01 :
      segmentEndParam B d (0 : Fin 6) =
        segmentStartParam B d (1 : Fin 6) := by
    apply Subtype.ext
    simp [segmentEndParam, segmentStartParam, segmentOffset]
  have h12 :
      segmentEndParam B d (1 : Fin 6) =
        segmentStartParam B d (2 : Fin 6) := by
    apply Subtype.ext
    simp [segmentEndParam, segmentStartParam, segmentOffset]
  have h23 :
      segmentEndParam B d (2 : Fin 6) =
        segmentStartParam B d (3 : Fin 6) := by
    apply Subtype.ext
    simp [segmentEndParam, segmentStartParam, segmentOffset]
  have h34 :
      segmentEndParam B d (3 : Fin 6) =
        segmentStartParam B d (4 : Fin 6) := by
    apply Subtype.ext
    simp [segmentEndParam, segmentStartParam, segmentOffset]
  have h45 :
      segmentEndParam B d (4 : Fin 6) =
        segmentStartParam B d (5 : Fin 6) := by
    apply Subtype.ext
    simp [segmentEndParam, segmentStartParam, segmentOffset]
  rw [h01, h12, h23, h34, h45,
    segmentStartParam_zero B d,
    segmentEndParam_last B d]
  unfold basePotential baseIntegral
  rw [basePoint_zero_eq_leftPoint,
    basePoint_end_eq_rightPoint,
    cellIntegral_self]
  ring

noncomputable def leftLegIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  cellIntegral η
    (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (apexPoint B f d) (leftPoint B f d)

noncomputable def rightLegIntegral
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) : ℂ :=
  cellIntegral η
    (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (apexPoint B f d) (rightPoint B f d)

theorem baseIntegral_eq_right_sub_left
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    baseIntegral η f d hd =
      rightLegIntegral η f d hd -
        leftLegIntegral η f d hd := by
  unfold baseIntegral rightLegIntegral leftLegIntegral
  exact cellIntegral_sub η
    (convex_faceTriangle B f d)
    (componentCapPoint B c f d hd)
    (continuous_componentCapMap B c f d hd)
    (apexPoint B f d) (leftPoint B f d) (rightPoint B f d)

/-- Seam pairing identifies the right radial integral of one triangle
with the left radial integral of its successor. -/
theorem rightLegIntegral_eq_successor_leftLeg
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd :
      B.rotationSystem.componentOf (G.dartVertex d) = c) :
    rightLegIntegral η f d hd =
      leftLegIntegral η f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd) := by
  let pr := rightLegTrianglePath B f d
  let pl := leftLegTrianglePath B f
    (CapCombinatorics.successor B.rotationSystem f d)
  have hr :=
    pathPrimValue_eq_cellIntegral η
      (convex_faceTriangle B f d)
      (componentCapPoint B c f d hd)
      (continuous_componentCapMap B c f d hd) pr
  have hl :=
    pathPrimValue_eq_cellIntegral η
      (convex_faceTriangle B f
        (CapCombinatorics.successor B.rotationSystem f d))
      (componentCapPoint B c f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd))
      (continuous_componentCapMap B c f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd)) pl
  have hp :=
    mapped_rightLeg_eq_successor_leftLeg B c f d hd
  change
    pathPrimValue η
        (pr.map
          (continuous_componentCapMap B c f d hd)).extend
        (pr.map
          (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn =
      rightLegIntegral η f d hd at hr
  change
    pathPrimValue η
        (pl.map
          (continuous_componentCapMap B c f
            (CapCombinatorics.successor B.rotationSystem f d)
            (successor_component B c f d hd))).extend
        (pl.map
          (continuous_componentCapMap B c f
            (CapCombinatorics.successor B.rotationSystem f d)
            (successor_component B c f d hd))).continuous_extend.continuousOn =
      leftLegIntegral η f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd) at hl
  let q :=
    (pl.map
      (continuous_componentCapMap B c f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd))).cast
      (component_apex_eq_successor_apex B c f d hd)
      (component_right_eq_successor_left B c f d hd)
  have hcast :
      pathPrimValue η q.extend
          q.continuous_extend.continuousOn =
        pathPrimValue η
          (pl.map
            (continuous_componentCapMap B c f
              (CapCombinatorics.successor B.rotationSystem f d)
              (successor_component B c f d hd))).extend
          (pl.map
            (continuous_componentCapMap B c f
              (CapCombinatorics.successor B.rotationSystem f d)
              (successor_component B c f d hd))).continuous_extend.continuousOn :=
    pathPrimValue_cast η _ _ _
  calc
    rightLegIntegral η f d hd =
        pathPrimValue η
          (pr.map
            (continuous_componentCapMap B c f d hd)).extend
          (pr.map
            (continuous_componentCapMap B c f d hd)).continuous_extend.continuousOn :=
      hr.symm
    _ = pathPrimValue η q.extend
          q.continuous_extend.continuousOn := by
      rw [hp]
    _ = pathPrimValue η
          (pl.map
            (continuous_componentCapMap B c f
              (CapCombinatorics.successor B.rotationSystem f d)
              (successor_component B c f d hd))).extend
          (pl.map
            (continuous_componentCapMap B c f
              (CapCombinatorics.successor B.rotationSystem f d)
              (successor_component B c f d hd))).continuous_extend.continuousOn :=
      hcast
    _ = leftLegIntegral η f
        (CapCombinatorics.successor B.rotationSystem f d)
        (successor_component B c f d hd) := hl

/-- The sum of the oriented cap-base integrals around a whole face is
zero. -/
theorem sum_baseIntegral_eq_zero
    (η : HolomorphicOneForms (ComponentSurface B c))
    (f : B.rotationSystem.Face)
    (hface :
      ∀ d : FaceDart B.rotationSystem f,
        B.rotationSystem.componentOf (G.dartVertex d) = c) :
    (∑ d : FaceDart B.rotationSystem f,
      baseIntegral η f d (hface d)) = 0 := by
  classical
  simp_rw [baseIntegral_eq_right_sub_left η f]
  rw [Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    (∑ d : FaceDart B.rotationSystem f,
        rightLegIntegral η f d (hface d)) =
      ∑ d : FaceDart B.rotationSystem f,
        leftLegIntegral η f
          (CapCombinatorics.successor B.rotationSystem f d)
          (successor_component B c f d (hface d)) := by
        apply Finset.sum_congr rfl
        intro d _
        exact rightLegIntegral_eq_successor_leftLeg
          η f d (hface d)
    _ = ∑ d : FaceDart B.rotationSystem f,
        leftLegIntegral η f d (hface d) := by
      simpa only [CapCombinatorics.successor] using
        (facePermOnFace B.rotationSystem f).sum_comp
          (fun d : FaceDart B.rotationSystem f =>
            leftLegIntegral η f d (hface d))

end Period

end PolygonalCapBoundaryPeriod
end SdpBounds
