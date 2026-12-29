import SdpBounds.Proofs.CapMetricGluing
import SdpBounds.Proofs.RibbonBandGluing

/-!
# Straight-side subdivision of a ribbon boundary step

A face step has total length `1 + squareArcLength`, but the clockwise
square arc can turn at corners. For polygonal gluing it is therefore
subdivided into six straight pieces: one unit band side, followed by the
head of the bottom side, the left, top, and right sides, and finally the
tail of the bottom side. In the non-wrapping case only the first square
piece is nonzero.

The sum theorem below is the exact bookkeeping needed to mark the base of
the corresponding cap triangle at the same six arclengths.
-/

namespace SdpBounds
namespace RibbonBoundarySegments

open Multigraph
open RibbonBoundaryGeometry

variable {G : Multigraph}

/-- Length of one of the six straight pieces in a face step. -/
noncomputable def segmentLength
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) : ℝ :=
  if i = 0 then
    1
  else if i = 1 then
    if successorEnd B d ≤ incomingStart B d then
      incomingStart B d - successorEnd B d
    else
      incomingStart B d
  else if i = 2 then
    if successorEnd B d ≤ incomingStart B d then 0 else 1
  else if i = 3 then
    if successorEnd B d ≤ incomingStart B d then 0 else 1
  else if i = 4 then
    if successorEnd B d ≤ incomingStart B d then 0 else 1
  else
    if successorEnd B d ≤ incomingStart B d then
      0
    else
      1 - successorEnd B d

theorem segmentLength_nonneg
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    0 ≤ segmentLength B d i := by
  have hin0 := incomingStart_nonneg B d
  have hin1 := incomingStart_le_one B d
  have hnext0 := successorEnd_nonneg B d
  have hnext1 := successorEnd_le_one B d
  by_cases h :
      successorEnd B d ≤ incomingStart B d <;>
    fin_cases i <;> simp [segmentLength, h] <;> linarith

/-- The six straight pieces have exactly the previously defined total face
step length. -/
theorem sum_segmentLength
    (B : RibbonBlueprint G) (d : G.Dart) :
    (∑ i : Fin 6, segmentLength B d i) =
      faceStepLength B d := by
  classical
  unfold faceStepLength squareArcLength
  by_cases h :
      successorEnd B d ≤ incomingStart B d
  · simp [segmentLength, h, Fin.sum_univ_succ]
  · simp [segmentLength, h, Fin.sum_univ_succ]
    ring

/-- Arclength at which the `i`th straight piece begins on the cap-triangle
base. -/
noncomputable def segmentOffset
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) : ℝ :=
  if i = 0 then
    0
  else if i = 1 then
    segmentLength B d 0
  else if i = 2 then
    segmentLength B d 0 + segmentLength B d 1
  else if i = 3 then
    segmentLength B d 0 + segmentLength B d 1 +
      segmentLength B d 2
  else if i = 4 then
    segmentLength B d 0 + segmentLength B d 1 +
      segmentLength B d 2 + segmentLength B d 3
  else
    segmentLength B d 0 + segmentLength B d 1 +
      segmentLength B d 2 + segmentLength B d 3 +
        segmentLength B d 4

theorem segmentOffset_nonneg
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    0 ≤ segmentOffset B d i := by
  have hin0 := incomingStart_nonneg B d
  have hin1 := incomingStart_le_one B d
  have hnext0 := successorEnd_nonneg B d
  have hnext1 := successorEnd_le_one B d
  by_cases h :
      successorEnd B d ≤ incomingStart B d <;>
    fin_cases i <;>
    simp [segmentOffset, segmentLength, h, Fin.ext_iff] <;>
    linarith

/-- A marked base subinterval never runs past the end of its cap-triangle
base. -/
theorem segmentOffset_add_length_le
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    segmentOffset B d i + segmentLength B d i ≤
      faceStepLength B d := by
  have hin0 := incomingStart_nonneg B d
  have hin1 := incomingStart_le_one B d
  have hnext0 := successorEnd_nonneg B d
  have hnext1 := successorEnd_le_one B d
  by_cases h :
      successorEnd B d ≤ incomingStart B d <;>
    fin_cases i <;>
    simp [segmentOffset, segmentLength, faceStepLength,
      squareArcLength, h, Fin.ext_iff] <;> linarith

/-- Explicit perimeter coordinate on the boundary of the unit square,
starting at `(0,0)` and running counterclockwise. -/
noncomputable def perimeterPoint (r : ℝ) : ℝ × ℝ :=
  if r ≤ 1 then
    (r, 0)
  else if r ≤ 2 then
    (1, r - 1)
  else if r ≤ 3 then
    (3 - r, 1)
  else
    (0, 4 - r)

theorem perimeterPoint_mem
    {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    RibbonBandGluing.InUnitSquare (perimeterPoint r) := by
  unfold perimeterPoint RibbonBandGluing.InUnitSquare
  split_ifs <;> simp only [Prod.fst, Prod.snd] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Perimeter coordinate of the start of the `i`th clockwise
square-boundary piece. Index zero is the band side and is assigned the
unused value zero. -/
noncomputable def squareSegmentStart
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) : ℝ :=
  if i = 1 then
    incomingStart B d
  else if i = 2 then
    0
  else if i = 3 then
    3
  else if i = 4 then
    2
  else
    1

/-- Every square-piece start lies on the perimeter coordinate interval. -/
theorem squareSegmentStart_mem
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    squareSegmentStart B d i ∈ Set.Icc (0 : ℝ) 4 := by
  have h0 := incomingStart_nonneg B d
  have h1 := incomingStart_le_one B d
  unfold squareSegmentStart
  split_ifs <;> constructor <;> norm_num <;> linarith

/-! ## Marked subintervals on cap-triangle bases -/

/-- Common parameter interval for a straight ribbon side and the matching
marked subinterval of the cap-triangle base. -/
abbrev SegmentParam
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :=
  Set.Icc (0 : ℝ) (segmentLength B d i)

noncomputable local instance segmentParamNonempty
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    Nonempty (SegmentParam B d i) :=
  Set.nonempty_Icc_subtype (segmentLength_nonneg B d i)

private theorem capBaseRatio_mem
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (t : SegmentParam B d i) :
    (segmentOffset B d i + (t : ℝ)) /
        faceStepLength B d ∈ Set.Icc (0 : ℝ) 1 := by
  have hs := faceStepLength_pos B d
  have hoff := segmentOffset_nonneg B d i
  have ht0 := t.property.1
  have htl := t.property.2
  have hend := segmentOffset_add_length_le B d i
  constructor
  · exact div_nonneg (by linarith) hs.le
  · apply (div_le_one hs).2
    linarith

private theorem capBasePoint_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : Fin 6) (t : SegmentParam B d i) :
    AffineMap.lineMap
        (IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.leftBase
            (faceStepLength B d)))
        (IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.rightBase
            (faceStepLength B d)))
        ((segmentOffset B d i + (t : ℝ)) /
          faceStepLength B d) ∈
      convexHull ℝ
        (CapMetricGluing.vertexSet
          (capRadius B f) (faceStepLength B d)) := by
  exact
    segment_subset_convexHull
      (s := CapMetricGluing.vertexSet
        (capRadius B f) (faceStepLength B d))
      (by simp [CapMetricGluing.vertexSet])
      (by simp [CapMetricGluing.vertexSet])
      (lineMap_mem_segment ℝ _ _
        (capBaseRatio_mem B d i t))

/-- The marked cap-base subinterval corresponding to one straight boundary
piece. -/
noncomputable def capBaseSegment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : Fin 6) :
    SegmentParam B d i →
      CapMetricGluing.FaceTriangle B f d :=
  fun t =>
    ⟨AffineMap.lineMap
        (IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.leftBase
            (faceStepLength B d)))
        (IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.rightBase
            (faceStepLength B d)))
        ((segmentOffset B d i + (t : ℝ)) /
          faceStepLength B d),
      capBasePoint_mem B f d i t⟩

private theorem norm_capBase_direction
    (B : RibbonBlueprint G) (d : G.Dart) :
    ‖IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.rightBase
            (faceStepLength B d)) -
        IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.leftBase
            (faceStepLength B d))‖ =
      faceStepLength B d := by
  have hsq :
      ‖IsoscelesCapTriangle.toEuclidean
            (IsoscelesCapTriangle.rightBase
              (faceStepLength B d)) -
          IsoscelesCapTriangle.toEuclidean
            (IsoscelesCapTriangle.leftBase
              (faceStepLength B d))‖ ^ 2 =
        faceStepLength B d ^ 2 := by
    rw [IsoscelesCapTriangle.normSq_toEuclidean_sub]
    unfold IsoscelesCapTriangle.sqLength
      IsoscelesCapTriangle.leftBase
      IsoscelesCapTriangle.rightBase
    ring
  nlinarith
    [norm_nonneg
      (IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.rightBase
            (faceStepLength B d)) -
        IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.leftBase
            (faceStepLength B d))),
      faceStepLength_pos B d]

/-- Each marked base subinterval is parameterized by genuine Euclidean
arclength, including the zero-length singleton pieces. -/
theorem capBaseSegment_isometry
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : Fin 6) :
    Isometry (capBaseSegment B f d i) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simp only [capBaseSegment, AffineMap.lineMap_apply_module']
  rw [show
    ((segmentOffset B d i + ↑u) / faceStepLength B d) •
          (IsoscelesCapTriangle.toEuclidean
              (IsoscelesCapTriangle.rightBase
                (faceStepLength B d)) -
            IsoscelesCapTriangle.toEuclidean
              (IsoscelesCapTriangle.leftBase
                (faceStepLength B d))) +
        IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.leftBase
            (faceStepLength B d)) -
      (((segmentOffset B d i + ↑v) / faceStepLength B d) •
          (IsoscelesCapTriangle.toEuclidean
              (IsoscelesCapTriangle.rightBase
                (faceStepLength B d)) -
            IsoscelesCapTriangle.toEuclidean
              (IsoscelesCapTriangle.leftBase
                (faceStepLength B d))) +
        IsoscelesCapTriangle.toEuclidean
          (IsoscelesCapTriangle.leftBase
            (faceStepLength B d))) =
      ((↑u - ↑v) / faceStepLength B d) •
        (IsoscelesCapTriangle.toEuclidean
            (IsoscelesCapTriangle.rightBase
              (faceStepLength B d)) -
          IsoscelesCapTriangle.toEuclidean
            (IsoscelesCapTriangle.leftBase
              (faceStepLength B d))) by module]
  rw [norm_smul, norm_capBase_direction B d,
    Real.norm_eq_abs, abs_div,
    abs_of_pos (faceStepLength_pos B d)]
  field_simp [ne_of_gt (faceStepLength_pos B d)]
  simp [Real.norm_eq_abs]

/-! ## Matching straight sides in the ribbon cells -/

/-- The long boundary side of the edge band represented by a dart. -/
noncomputable def bandLongBoundaryPoint
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : SegmentParam B d 0) : ℝ × ℝ :=
  if d.2 = false then
    ((t : ℝ), B.width d.1)
  else
    (1 - (t : ℝ), 0)

theorem bandLongBoundaryPoint_mem
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : SegmentParam B d 0) :
    RibbonBandGluing.InBandRectangle B d.1
      (bandLongBoundaryPoint B d t) := by
  have ht0 := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := by
    simpa [segmentLength] using t.property.2
  unfold bandLongBoundaryPoint
    RibbonBandGluing.InBandRectangle
  split_ifs
  · simp only [Prod.fst, Prod.snd]
    exact ⟨ht0, ht1, (B.width_pos d.1).le, le_rfl⟩
  · simp only [Prod.fst, Prod.snd]
    exact ⟨by linarith, by linarith, le_rfl,
      (B.width_pos d.1).le⟩

/-- The band long side as a map into its closed rectangle. -/
noncomputable def bandLongBoundary
    (B : RibbonBlueprint G) (d : G.Dart) :
    SegmentParam B d 0 →
      RibbonBandGluing.BandRectangleCell B d.1 :=
  fun t =>
    ⟨bandLongBoundaryPoint B d t,
      bandLongBoundaryPoint_mem B d t⟩

theorem bandLongBoundary_isometry
    (B : RibbonBlueprint G) (d : G.Dart) :
    Isometry (bandLongBoundary B d) := by
  apply Isometry.of_dist_eq
  intro u v
  change
    dist (bandLongBoundaryPoint B d u)
        (bandLongBoundaryPoint B d v) =
      dist (u : ℝ) (v : ℝ)
  unfold bandLongBoundaryPoint
  split_ifs
  · simp [Prod.dist_eq, Real.dist_eq]
  · change
      max |(1 - (u : ℝ)) - (1 - v)| |(0 : ℝ) - 0| =
        |(u : ℝ) - v|
    rw [show
      (1 - (u : ℝ)) - (1 - v) = (v : ℝ) - u by ring]
    simp [abs_sub_comm]

/-- Straight coordinate map for a clockwise square-boundary piece. The six
formulas are respectively a harmless bottom-side default, the bottom head
traversed leftwards, the left side upwards, the top side rightwards, the
right side downwards, and the bottom tail traversed leftwards. -/
noncomputable def squareBoundaryPoint
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (t : SegmentParam B d i) : ℝ × ℝ :=
  if i = 1 then
    (incomingStart B d - (t : ℝ), 0)
  else if i = 2 then
    (0, (t : ℝ))
  else if i = 3 then
    ((t : ℝ), 1)
  else if i = 4 then
    (1, 1 - (t : ℝ))
  else
    (1 - (t : ℝ), 0)

theorem squareBoundaryPoint_mem
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (t : SegmentParam B d i) :
    RibbonBandGluing.InUnitSquare
      (squareBoundaryPoint B d i t) := by
  have hin0 := incomingStart_nonneg B d
  have hin1 := incomingStart_le_one B d
  have hnext0 := successorEnd_nonneg B d
  have hnext1 := successorEnd_le_one B d
  have ht0 := t.property.1
  have htl := t.property.2
  by_cases h :
      successorEnd B d ≤ incomingStart B d <;>
    fin_cases i <;>
    simp [squareBoundaryPoint, segmentLength, h, Fin.ext_iff,
      RibbonBandGluing.InUnitSquare] at htl ⊢ <;>
    exact ⟨by linarith, by linarith⟩

/-- A straight square-boundary piece as a map into the closed unit square. -/
noncomputable def squareBoundary
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    SegmentParam B d i → RibbonBandGluing.UnitSquareCell :=
  fun t =>
    ⟨squareBoundaryPoint B d i t,
      squareBoundaryPoint_mem B d i t⟩

theorem squareBoundary_isometry
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    Isometry (squareBoundary B d i) := by
  apply Isometry.of_dist_eq
  intro u v
  change
    dist (squareBoundaryPoint B d i u)
        (squareBoundaryPoint B d i v) =
      dist (u : ℝ) (v : ℝ)
  fin_cases i <;>
    simp [squareBoundaryPoint, Prod.dist_eq, Real.dist_eq,
      Fin.ext_iff, abs_sub_comm]
  all_goals
    congr 1
    ring

/-- Literal quotient attaching the unit band side of a face step to the
first marked subinterval of its cap-triangle base. -/
abbrev BandCapAttachment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :=
  Metric.GlueSpace
    (bandLongBoundary_isometry B d)
    (capBaseSegment_isometry B f d 0)

/-- Literal quotient attaching one straight square-boundary piece to its
matching marked cap-base subinterval.  It is intended for indices `1`
through `5`; index `0` remains a well-formed harmless auxiliary gluing. -/
abbrev SquareCapAttachment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : Fin 6) :=
  Metric.GlueSpace
    (squareBoundary_isometry B d i)
    (capBaseSegment_isometry B f d i)

theorem bandCapAttachment_commutes
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Metric.toGlueL
          (bandLongBoundary_isometry B d)
          (capBaseSegment_isometry B f d 0) ∘
        bandLongBoundary B d =
      Metric.toGlueR
          (bandLongBoundary_isometry B d)
          (capBaseSegment_isometry B f d 0) ∘
        capBaseSegment B f d 0 :=
  Metric.toGlue_commute _ _

theorem squareCapAttachment_commutes
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : Fin 6) :
    Metric.toGlueL
          (squareBoundary_isometry B d i)
          (capBaseSegment_isometry B f d i) ∘
        squareBoundary B d i =
      Metric.toGlueR
          (squareBoundary_isometry B d i)
          (capBaseSegment_isometry B f d i) ∘
        capBaseSegment B f d i :=
  Metric.toGlue_commute _ _

end RibbonBoundarySegments
end SdpBounds
