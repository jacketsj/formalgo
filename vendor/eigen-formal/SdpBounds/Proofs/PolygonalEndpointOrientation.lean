import SdpBounds.Proofs.PolygonalEndpointAngles

/-!
# Orientation of the finite endpoint link

Every raw polygonal cell carries the complex orientation used by the flat
charts.  For a boundary ray, the sign of the cross product from its inward
tangent to a fixed interior point records whether the cell lies to the left
or to the right of that ray.  This definition also works at subdivision
points in the middle of a straight polygon side.

The purpose of this file is to turn the geometric orientation into a finite
invariant of endpoint rays.  It is used to select one of the two directed
successor circuits before unwrapping the cone angle.
-/

namespace SdpBounds
namespace PolygonalEndpointOrientation

open PolygonalEndpointCombinatorics
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalGlueClosed
open PolygonalSurfaceQuotient
open RibbonBoundarySegments
open PolygonalEndpointSquareRays
open PolygonalEndpointBandRays
open PolygonalEndpointCapRays
open PolygonalEndpointIsolatedRays

variable {G : Multigraph}

/-- A fixed point strictly inside the raw cell containing `x`, expressed in
that cell's ordinary complex coordinate. -/
noncomputable def rawInteriorCoord
    (B : RibbonBlueprint G) : RawCell B → ℂ
  | Sum.inl _ =>
      ((1 / 2 : ℝ) : ℂ) + Complex.I * (1 / 2 : ℝ)
  | Sum.inr (Sum.inl ⟨e, _⟩) =>
      ((1 / 2 : ℝ) : ℂ) + Complex.I * (B.width e / 2 : ℝ)
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, _⟩)) =>
      Complex.I *
        (IsoscelesCapTriangle.height
          (RibbonBoundaryGeometry.capRadius B f)
          (RibbonBoundaryGeometry.faceStepLength B d) / 3 : ℝ)
  | Sum.inr (Sum.inr (Sum.inr _)) =>
      ((1 / 2 : ℝ) : ℂ) + Complex.I * (1 / 2 : ℝ)

/-- Signed cross product from the inward boundary derivative to a fixed
interior point of the same raw polygon. -/
noncomputable def interiorCross
    (B : RibbonBlueprint G) (p : EndpointFlag B) : ℝ :=
  ((starRingEnd ℂ (rayDerivative B p)) *
    (rawInteriorCoord B (rawPoint B p) -
      rawCoord B (rawPoint B p))).im

/-- Whether the left occurrence of a paired side follows the
counterclockwise boundary orientation of its raw polygon.  This is read
directly from the five gluing formulas:

* square attachment and isolated-square sides run counterclockwise;
* band long sides, clockwise square-cap pieces, and right radial cap legs
  run clockwise.

The right occurrence always has the opposite boundary orientation because
all side pairings reverse polygon-boundary orientation. -/
def leftBoundaryForward
    (B : RibbonBlueprint G) : GlueIndex B → Bool
  | Sum.inl _ => true
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (Sum.inl _)) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => true

/-- Direction of one literal side occurrence relative to the
counterclockwise boundary of its raw polygon. -/
def boundaryForward
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) : Bool :=
  if right then !(leftBoundaryForward B j)
  else leftBoundaryForward B j

/-- The two-color orientation of an endpoint ray.  The endpoint bit records
whether the ray starts at the terminal end of its parametrized side; xor
with the boundary direction makes the color intrinsic to the directed
polygon boundary. -/
def rayOrientation
    (B : RibbonBlueprint G) (p : EndpointFlag B) : Bool :=
  xor p.2.2 (boundaryForward B p.1 p.2.1)

set_option maxHeartbeats 2000000 in
/-- The combinatorial orientation bit is exactly the sign of the physical
cross product from the inward boundary derivative to the interior of its
raw polygon.  This is the finite geometric check which rules out two
distinct endpoint rays pointing in the same positive direction. -/
theorem interiorCross_pos_iff_orientation
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    (0 < interiorCross B p) ↔ rayOrientation B p = true := by
  rcases p with ⟨j, right, terminal⟩
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;> cases terminal
  all_goals try fin_cases i
  all_goals
    simp [interiorCross, rayOrientation, boundaryForward,
      leftBoundaryForward, rayDerivative, sideMultiplier, sideStart,
      rawInteriorCoord, rawCoord, rawPoint, rawSquare, rawBand,
      rawCapTriangle, rawIsolatedCap, glueSide, glueLeft, glueRight,
      glueLength, RibbonBlueprint.dartWidth,
      glueEndpointParam, RibbonBandGluing.squareAttach,
      RibbonBandGluing.bandAttach, RibbonBandGluing.squarePoint,
      RibbonBandGluing.bandPoint, bandLongBoundary,
      bandLongBoundaryPoint, capBaseSegment, squareBoundary,
      squareBoundaryPoint, CapMetricGluing.faceRightLeg,
      CapMetricGluing.faceLeftLeg, CapMetricGluing.rightLeg,
      CapMetricGluing.leftLeg, IsoscelesCapTriangle.apex,
      IsoscelesCapTriangle.leftBase, IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.toEuclidean, AffineMap.lineMap_apply_module',
      squareSide, squareSidePoint, oppositeSquareSide,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  all_goals first | split_ifs at * | skip
  all_goals norm_num at *
  all_goals
    try field_simp [ne_of_gt (glueLength_pos B _),
      ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B _),
      ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B _)]
  all_goals ring_nf at *
  all_goals try simp [ne_of_gt (B.width_pos _)]
  all_goals try
    have hseg0 :
        segmentLength B (d : G.Dart) 0 = 1 := by
      simp [segmentLength]
  all_goals try
    have hR : 0 < RibbonBoundaryGeometry.capRadius B f :=
      RibbonBoundaryGeometry.capRadius_pos B f
    have hs : 0 < RibbonBoundaryGeometry.faceStepLength B (d : G.Dart) :=
      RibbonBoundaryGeometry.faceStepLength_pos B (d : G.Dart)
    have htri :
        RibbonBoundaryGeometry.faceStepLength B (d : G.Dart) <
          2 * RibbonBoundaryGeometry.capRadius B f :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
    have hH : 0 < IsoscelesCapTriangle.height
        (RibbonBoundaryGeometry.capRadius B f)
        (RibbonBoundaryGeometry.faceStepLength B (d : G.Dart)) :=
      IsoscelesCapTriangle.height_pos hR hs.le htri
  all_goals try simp [hseg0]
  all_goals try simp [ne_of_gt i.property.2]
  all_goals try
    have hsi : 0 < segmentLength B (d : G.Dart) i :=
      i.property.2
  all_goals try
    let d' :=
      CapCombinatorics.successor B.rotationSystem f d
    have hs' :
        0 < RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart) :=
      RibbonBoundaryGeometry.faceStepLength_pos B (d' : G.Dart)
    have htri' :
        RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart) <
          2 * RibbonBoundaryGeometry.capRadius B f :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d'
    have hH' : 0 < IsoscelesCapTriangle.height
        (RibbonBoundaryGeometry.capRadius B f)
        (RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart)) :=
      IsoscelesCapTriangle.height_pos hR hs'.le htri'
  all_goals try exact (B.width_pos _).le
  all_goals try exact B.width_pos _
  all_goals try positivity
  all_goals try
    have hp : 0 <
        RibbonBoundaryGeometry.faceStepLength B (d : G.Dart) *
          IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B (d : G.Dart)) *
          (RibbonBoundaryGeometry.capRadius B f)⁻¹ := by
      exact mul_pos (mul_pos hs hH) (inv_pos.mpr hR)
    nlinarith
  all_goals
    have hp' : 0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart)) *
          RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart) *
          (RibbonBoundaryGeometry.capRadius B f)⁻¹ := by
      exact mul_pos (mul_pos hH' hs') (inv_pos.mpr hR)
    dsimp only [d'] at hp' ⊢
    nlinarith

set_option maxHeartbeats 2000000 in
/-- The opposite orientation bit is exactly strict negativity of the same
physical cross product. -/
theorem interiorCross_neg_iff_orientation_false
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    (interiorCross B p < 0) ↔ rayOrientation B p = false := by
  rcases p with ⟨j, right, terminal⟩
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;> cases terminal
  all_goals try fin_cases i
  all_goals
    simp [interiorCross, rayOrientation, boundaryForward,
      leftBoundaryForward, rayDerivative, sideMultiplier, sideStart,
      rawInteriorCoord, rawCoord, rawPoint, rawSquare, rawBand,
      rawCapTriangle, rawIsolatedCap, glueSide, glueLeft, glueRight,
      glueLength, RibbonBlueprint.dartWidth,
      glueEndpointParam, RibbonBandGluing.squareAttach,
      RibbonBandGluing.bandAttach, RibbonBandGluing.squarePoint,
      RibbonBandGluing.bandPoint, bandLongBoundary,
      bandLongBoundaryPoint, capBaseSegment, squareBoundary,
      squareBoundaryPoint, CapMetricGluing.faceRightLeg,
      CapMetricGluing.faceLeftLeg, CapMetricGluing.rightLeg,
      CapMetricGluing.leftLeg, IsoscelesCapTriangle.apex,
      IsoscelesCapTriangle.leftBase, IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.toEuclidean, AffineMap.lineMap_apply_module',
      squareSide, squareSidePoint, oppositeSquareSide,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  all_goals first | split_ifs at * | skip
  all_goals norm_num at *
  all_goals
    try field_simp [ne_of_gt (glueLength_pos B _),
      ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B _),
      ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B _)]
  all_goals ring_nf at *
  all_goals try simp [ne_of_gt (B.width_pos _)]
  all_goals try
    have hseg0 :
        segmentLength B (d : G.Dart) 0 = 1 := by
      simp [segmentLength]
  all_goals try
    have hR : 0 < RibbonBoundaryGeometry.capRadius B f :=
      RibbonBoundaryGeometry.capRadius_pos B f
    have hs : 0 < RibbonBoundaryGeometry.faceStepLength B (d : G.Dart) :=
      RibbonBoundaryGeometry.faceStepLength_pos B (d : G.Dart)
    have htri :
        RibbonBoundaryGeometry.faceStepLength B (d : G.Dart) <
          2 * RibbonBoundaryGeometry.capRadius B f :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
    have hH : 0 < IsoscelesCapTriangle.height
        (RibbonBoundaryGeometry.capRadius B f)
        (RibbonBoundaryGeometry.faceStepLength B (d : G.Dart)) :=
      IsoscelesCapTriangle.height_pos hR hs.le htri
  all_goals try simp [hseg0]
  all_goals try simp [ne_of_gt i.property.2]
  all_goals try
    have hsi : 0 < segmentLength B (d : G.Dart) i :=
      i.property.2
  all_goals try
    let d' :=
      CapCombinatorics.successor B.rotationSystem f d
    have hs' :
        0 < RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart) :=
      RibbonBoundaryGeometry.faceStepLength_pos B (d' : G.Dart)
    have htri' :
        RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart) <
          2 * RibbonBoundaryGeometry.capRadius B f :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d'
    have hH' : 0 < IsoscelesCapTriangle.height
        (RibbonBoundaryGeometry.capRadius B f)
        (RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart)) :=
      IsoscelesCapTriangle.height_pos hR hs'.le htri'
  all_goals try exact (B.width_pos _).le
  all_goals try exact B.width_pos _
  all_goals try positivity
  all_goals try
    have hp : 0 <
        RibbonBoundaryGeometry.faceStepLength B (d : G.Dart) *
          IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B (d : G.Dart)) *
          (RibbonBoundaryGeometry.capRadius B f)⁻¹ := by
      exact mul_pos (mul_pos hs hH) (inv_pos.mpr hR)
    nlinarith
  all_goals
    have hp' : 0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart)) *
          RibbonBoundaryGeometry.faceStepLength B (d' : G.Dart) *
          (RibbonBoundaryGeometry.capRadius B f)⁻¹ := by
      exact mul_pos (mul_pos hH' hs') (inv_pos.mpr hR)
    dsimp only [d'] at hp' ⊢
    nlinarith

/-- Crossing a paired side reverses the directed-link orientation. -/
@[simp] theorem rayOrientation_across
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayOrientation B (across B p) = !(rayOrientation B p) := by
  rcases p with ⟨j, right, terminal⟩
  cases right <;> cases terminal <;>
    simp [rayOrientation, boundaryForward, across]

/-- The orientation color of a vertex ray is the color of its endpoint
flag. -/
def vertexRayOrientation
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) : Bool :=
  rayOrientation B r.2.1

@[simp] theorem vertexRayOrientation_acrossRay
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (r : VertexRay B u) :
    vertexRayOrientation B (acrossRay B r) =
      !(vertexRayOrientation B r) := by
  exact rayOrientation_across B r.2.1

/-! ## Literal checks on the four elementary polygon corner families -/

@[simp] theorem rayOrientation_squareAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rayOrientation B (squareAttachFlag B d terminal) = !terminal := by
  cases terminal <;> rfl

@[simp] theorem rayOrientation_squareCapFlag
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    rayOrientation B (squareCapFlag B f d i terminal) = terminal := by
  cases terminal <;> rfl

/-- Any distinct ray at the same square attachment corner has the opposite
orientation color.  The interval-order classification handles another
attachment occurrence; the outer-boundary classification handles a
positive square-cap occurrence. -/
theorem rayOrientation_eq_not_of_squareAttach
    (B : RibbonBlueprint G)
    (d : G.Dart) (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (squareAttachFlag B d terminal))
    (hqne : q ≠ squareAttachFlag B d terminal) :
    rayOrientation B q =
      !(rayOrientation B (squareAttachFlag B d terminal)) := by
  rcases endpointFlag_at_squareAttach_cases B d terminal q hq with
      ⟨k, otherTerminal, rfl⟩ |
      ⟨f, e, i, otherTerminal, rfl⟩
  · rcases
      squareAttachFlag_eq_or_ordered
        B d k terminal otherTerminal hq with
      heq | hbefore | hafter
    · exact False.elim (hqne heq)
    · rcases hbefore with ⟨_, hot, ht⟩
      subst otherTerminal
      subst terminal
      rfl
    · rcases hafter with ⟨_, ht, hot⟩
      subst terminal
      subst otherTerminal
      rfl
  · rcases
      squareAttach_eq_squareCap_cases
        B d terminal e i otherTerminal hq.symm with
      hfirst | hfour | hfive
    · rcases hfirst with ⟨_, hot, ht, _⟩
      subst otherTerminal
      subst terminal
      rfl
    · rcases hfour with ⟨_, hot, ht, _, _⟩
      subst otherTerminal
      subst terminal
      rfl
    · rcases hfive with ⟨_, hot, ht, _⟩
      subst otherTerminal
      subst terminal
      rfl

@[simp] theorem rayOrientation_bandLongAtAttachCorner
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rayOrientation B
        (PolygonalEndpointBandRays.bandLongAtAttachCorner
          B d terminal) =
      !(rayOrientation B
        (PolygonalEndpointBandRays.bandAttachFlag B d terminal)) := by
  rcases d with ⟨e, side⟩
  cases side <;> cases terminal <;>
    rfl

@[simp] theorem rayOrientation_bandAttachAtLongCorner
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rayOrientation B
        (bandAttachAtLongCorner B d terminal) =
      !(rayOrientation B (bandLongFlag B d terminal)) := by
  rcases d with ⟨e, side⟩
  cases side <;> cases terminal <;>
    rfl

theorem bandLongAtAttach_of_attachAtLong
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    bandLongAtAttachCorner B
        (if terminal then G.reverseDart d else d) (!terminal) =
      bandLongFlag B d terminal := by
  rcases d with ⟨e, side⟩
  cases side <;> cases terminal <;>
    rfl

/-- Any distinct ray at a rectangular band's short-side corner has the
opposite orientation color. -/
theorem rayOrientation_eq_not_of_bandAttach
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (bandAttachFlag B d terminal))
    (hqne : q ≠ bandAttachFlag B d terminal) :
    rayOrientation B q =
      !(rayOrientation B (bandAttachFlag B d terminal)) := by
  rcases endpointFlag_eq_attach_or_longAtAttach
      B d terminal q hq with h | h
  · exact False.elim (hqne h)
  · subst q
    exact rayOrientation_bandLongAtAttachCorner B d terminal

/-- Any distinct ray at a rectangular band's long-side corner has the
opposite orientation color. -/
theorem rayOrientation_eq_not_of_bandLong
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (bandLongFlag B d terminal))
    (hqne : q ≠ bandLongFlag B d terminal) :
    rayOrientation B q =
      !(rayOrientation B (bandLongFlag B d terminal)) := by
  let k := if terminal then G.reverseDart d else d
  let otherTerminal := !terminal
  have hqattach :
      rawPoint B q =
        rawPoint B (bandAttachFlag B k otherTerminal) := by
    exact hq.trans
      (rawPoint_bandAttachAtLongCorner B d terminal).symm
  rcases endpointFlag_eq_attach_or_longAtAttach
      B k otherTerminal q hqattach with h | h
  · subst q
    exact rayOrientation_bandAttachAtLongCorner B d terminal
  · exfalso
    apply hqne
    exact h.trans
      (bandLongAtAttach_of_attachAtLong B d terminal)

@[simp] theorem rayOrientation_capLeft_apex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    rayOrientation B
        (PolygonalEndpointCapRays.capLeftFlag B f d false) =
      !(rayOrientation B
        (PolygonalEndpointCapRays.capRightFlag B f d false)) := by
  rfl

/-- Any distinct radial ray at the apex of a cap triangle has the opposite
orientation color. -/
theorem rayOrientation_eq_not_of_capRightApex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (capRightFlag B f d false))
    (hqne : q ≠ capRightFlag B f d false) :
    rayOrientation B q =
      !(rayOrientation B (capRightFlag B f d false)) := by
  rcases endpointFlag_eq_capRightApex_or_left
      B f d q hq with h | h
  · exact False.elim (hqne h)
  · subst q
    exact rayOrientation_capLeft_apex B f d

theorem rayOrientation_eq_not_of_capLeftApex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (capLeftFlag B f d false))
    (hqne : q ≠ capLeftFlag B f d false) :
    rayOrientation B q =
      !(rayOrientation B (capLeftFlag B f d false)) := by
  have hqright :
      rawPoint B q = rawPoint B (capRightFlag B f d false) :=
    hq.trans (rawPoint_capLeftFlag_apex B f d)
  rcases endpointFlag_eq_capRightApex_or_left
      B f d q hqright with h | h
  · subst q
    rfl
  · exact False.elim (hqne h)

@[simp] theorem leftBoundaryForward_capBaseIndex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalEndpointCapRays.CapBasePiece B d) :
    leftBoundaryForward B
        (PolygonalEndpointCapRays.capBaseIndex B f d i) = false := by
  by_cases hi : (i : Fin 6) = 0 <;>
    simp [PolygonalEndpointCapRays.capBaseIndex, hi,
      leftBoundaryForward]

@[simp] theorem rayOrientation_capBaseFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalEndpointCapRays.CapBasePiece B d)
    (terminal : Bool) :
    rayOrientation B
        (PolygonalEndpointCapRays.capBaseFlag
          B f d i terminal) = !terminal := by
  unfold PolygonalEndpointCapRays.capBaseFlag rayOrientation
    boundaryForward
  rw [leftBoundaryForward_capBaseIndex]
  cases terminal <;> rfl

/-- At either endpoint of an active cap-base piece, the explicitly adjacent
base or radial flag has the opposite orientation color. -/
theorem exists_oppositeOrientation_at_capBase
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalEndpointCapRays.CapBasePiece B d)
    (terminal : Bool) :
    ∃ q : EndpointFlag B,
      rawPoint B q =
          rawPoint B
            (PolygonalEndpointCapRays.capBaseFlag
              B f d i terminal) ∧
      q ≠ PolygonalEndpointCapRays.capBaseFlag
            B f d i terminal ∧
      rayOrientation B q =
        !(rayOrientation B
          (PolygonalEndpointCapRays.capBaseFlag
            B f d i terminal)) := by
  cases terminal
  · by_cases hi :
        i = PolygonalEndpointCapRays.capBaseZeroPiece B d
    · subst i
      refine
        ⟨PolygonalEndpointCapRays.capLeftFlag B f d true,
          PolygonalEndpointCapRays.rawPoint_capLeftTerminal_eq_baseZeroStart
            B f d,
          PolygonalEndpointCapRays.capLeftFlag_terminal_ne_capBaseFlag
            B f d
              (PolygonalEndpointCapRays.capBaseZeroPiece B d) false,
          ?_⟩
      rfl
    · obtain ⟨k, hk⟩ :=
        PolygonalEndpointCapRays.exists_capBasePredecessor B d i hi
      refine
        ⟨PolygonalEndpointCapRays.capBaseFlag B f d k true,
          (PolygonalEndpointCapRays.rawPoint_capBaseFlag_eq_iff_position_eq
            B f d k i true false).mpr hk,
          ?_, ?_⟩
      · intro h
        have ht := congrArg
          (fun p : EndpointFlag B => p.2.2) h
        exact Bool.noConfusion ht
      · simp
  · rcases
      PolygonalEndpointCapRays.exists_capBaseSuccessor_or_end
        B d i with hsucc | hend
    · obtain ⟨k, hk⟩ := hsucc
      refine
        ⟨PolygonalEndpointCapRays.capBaseFlag B f d k false,
          (PolygonalEndpointCapRays.rawPoint_capBaseFlag_eq_iff_position_eq
            B f d k i false true).mpr hk,
          ?_, ?_⟩
      · intro h
        have ht := congrArg
          (fun p : EndpointFlag B => p.2.2) h
        exact Bool.noConfusion ht
      · simp
    · refine
        ⟨PolygonalEndpointCapRays.capRightFlag B f d true,
          PolygonalEndpointCapRays.rawPoint_capRightTerminal_eq_of_position_eq_end
            B f d i true hend,
          PolygonalEndpointCapRays.capRightFlag_terminal_ne_capBaseFlag
            B f d i true,
          ?_⟩
      rw [rayOrientation_capBaseFlag]
      rfl

/-- Any distinct ray at the same cap-base corner has the opposite
orientation; uniqueness of the second ray removes the choice made in the
preceding construction. -/
theorem rayOrientation_eq_not_of_capBase
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalEndpointCapRays.CapBasePiece B d)
    (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B
          (PolygonalEndpointCapRays.capBaseFlag
            B f d i terminal))
    (hqne :
      q ≠ PolygonalEndpointCapRays.capBaseFlag
        B f d i terminal) :
    rayOrientation B q =
      !(rayOrientation B
        (PolygonalEndpointCapRays.capBaseFlag
          B f d i terminal)) := by
  obtain ⟨r, hr, hrne, hrorient⟩ :=
    exists_oppositeOrientation_at_capBase B f d i terminal
  have hqr : q = r :=
    PolygonalEndpointCapRays.endpointFlag_eq_of_rawPoint_eq_capBase_of_ne
      B f d i terminal q r hq hr hqne hrne
  simpa only [hqr] using hrorient

/-- Any distinct ray at the terminal endpoint of a cap's right radial leg
has the opposite orientation color. -/
theorem rayOrientation_eq_not_of_capRightBase
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (capRightFlag B f d true))
    (hqne : q ≠ capRightFlag B f d true) :
    rayOrientation B q =
      !(rayOrientation B (capRightFlag B f d true)) := by
  obtain ⟨i, hi⟩ := exists_capBasePiece_at_end B d
  have hpbase :
      rawPoint B (capRightFlag B f d true) =
        rawPoint B (capBaseFlag B f d i true) :=
    rawPoint_capRightTerminal_eq_of_position_eq_end
      B f d i true hi
  have hqbase :
      rawPoint B q = rawPoint B (capBaseFlag B f d i true) :=
    hq.trans hpbase
  have hpne :
      capRightFlag B f d true ≠ capBaseFlag B f d i true :=
    capRightFlag_terminal_ne_capBaseFlag B f d i true
  by_cases hqeq : q = capBaseFlag B f d i true
  · subst q
    rw [rayOrientation_capBaseFlag]
    rfl
  · have hqp :
        q = capRightFlag B f d true :=
      endpointFlag_eq_of_rawPoint_eq_capBase_of_ne
        B f d i true q (capRightFlag B f d true)
        hqbase hpbase hqeq hpne
    exact False.elim (hqne hqp)

/-- Any distinct ray at the terminal endpoint of a cap's left radial leg
has the opposite orientation color. -/
theorem rayOrientation_eq_not_of_capLeftBase
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (capLeftFlag B f d true))
    (hqne : q ≠ capLeftFlag B f d true) :
    rayOrientation B q =
      !(rayOrientation B (capLeftFlag B f d true)) := by
  let i := capBaseZeroPiece B d
  have hpbase :
      rawPoint B (capLeftFlag B f d true) =
        rawPoint B (capBaseFlag B f d i false) :=
    rawPoint_capLeftTerminal_eq_baseZeroStart B f d
  have hqbase :
      rawPoint B q = rawPoint B (capBaseFlag B f d i false) :=
    hq.trans hpbase
  have hpne :
      capLeftFlag B f d true ≠ capBaseFlag B f d i false :=
    capLeftFlag_terminal_ne_capBaseFlag B f d i false
  by_cases hqeq : q = capBaseFlag B f d i false
  · subst q
    rw [rayOrientation_capBaseFlag]
    rfl
  · have hqp :
        q = capLeftFlag B f d true :=
      endpointFlag_eq_of_rawPoint_eq_capBase_of_ne
        B f d i false q (capLeftFlag B f d true)
        hqbase hpbase hqeq hpne
    exact False.elim (hqne hqp)

set_option maxHeartbeats 800000 in
/-- At each endpoint of a positive square-cap boundary piece, the adjacent
square-side occurrence has the opposite orientation color. -/
theorem exists_oppositeOrientation_at_squareCap
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    ∃ q : EndpointFlag B,
      q ≠ squareCapFlag B f d i terminal ∧
      rawPoint B q = rawPoint B (squareCapFlag B f d i terminal) ∧
      rayOrientation B q =
        !(rayOrientation B (squareCapFlag B f d i terminal)) := by
  have hwrap := positiveSquareSegment_wrap B i
  rcases i with ⟨i, hi0, hpos⟩
  fin_cases i
  · exact False.elim (hi0 rfl)
  · exact False.elim (segmentLength_one_not_pos B d hpos)
  · cases terminal
    · change
        ∃ q, q ≠
            squareCapFlag B f d (segmentTwo B d hwrap) false ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d (segmentTwo B d hwrap) false) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d (segmentTwo B d hwrap) false))
      refine
        ⟨squareAttachFlag B (G.reverseDart (d : G.Dart)) false,
          ?_, rawPoint_segmentTwo_start B d hwrap, by simp⟩
      intro h
      have hj := congrArg (fun z : EndpointFlag B => z.1) h
      simp [squareAttachFlag, squareCapFlag] at hj
    · change
        ∃ q, q ≠
            squareCapFlag B f d (segmentTwo B d hwrap) true ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d (segmentTwo B d hwrap) true) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d (segmentTwo B d hwrap) true))
      refine
        ⟨squareCapFlag B f d (segmentThree B d hwrap) false,
          ?_, (rawPoint_segmentTwo_end_eq_three_start
            B d hwrap).symm, by simp⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
  · cases terminal
    · change
        ∃ q, q ≠
            squareCapFlag B f d (segmentThree B d hwrap) false ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d (segmentThree B d hwrap) false) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d (segmentThree B d hwrap) false))
      refine
        ⟨squareCapFlag B f d (segmentTwo B d hwrap) true,
          ?_, rawPoint_segmentTwo_end_eq_three_start B d hwrap, by simp⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
    · change
        ∃ q, q ≠
            squareCapFlag B f d (segmentThree B d hwrap) true ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d (segmentThree B d hwrap) true) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d (segmentThree B d hwrap) true))
      refine
        ⟨squareCapFlag B f d (segmentFour B d hwrap) false,
          ?_, (rawPoint_segmentThree_end_eq_four_start
            B d hwrap).symm, by simp⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
  · cases terminal
    · change
        ∃ q, q ≠
            squareCapFlag B f d (segmentFour B d hwrap) false ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d (segmentFour B d hwrap) false) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d (segmentFour B d hwrap) false))
      refine
        ⟨squareCapFlag B f d (segmentThree B d hwrap) true,
          ?_, rawPoint_segmentThree_end_eq_four_start B d hwrap, by simp⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
    · change
        ∃ q, q ≠
            squareCapFlag B f d (segmentFour B d hwrap) true ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d (segmentFour B d hwrap) true) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d (segmentFour B d hwrap) true))
      by_cases hfive : 0 < segmentLength B d 5
      · refine
          ⟨squareCapFlag B f d ⟨5, by decide, hfive⟩ false,
            ?_, (rawPoint_segmentFour_end_eq_five_start
              B d hwrap hfive).symm, by simp⟩
        intro h
        have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
        simp [squareCapFlag] at ht
      · refine
          ⟨squareAttachFlag B
              (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) true,
            ?_, (rawPoint_segmentFour_end_of_five_zero
              B d hwrap hfive).symm, by simp⟩
        intro h
        have hj := congrArg (fun z : EndpointFlag B => z.1) h
        simp [squareAttachFlag, squareCapFlag] at hj
  · cases terminal
    · change
        ∃ q, q ≠
            squareCapFlag B f d ⟨5, hi0, hpos⟩ false ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d ⟨5, hi0, hpos⟩ false) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d ⟨5, hi0, hpos⟩ false))
      refine
        ⟨squareCapFlag B f d (segmentFour B d hwrap) true,
          ?_, rawPoint_segmentFour_end_eq_five_start
            B d hwrap hpos, by simp⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
    · change
        ∃ q, q ≠
            squareCapFlag B f d ⟨5, hi0, hpos⟩ true ∧
          rawPoint B q =
            rawPoint B
              (squareCapFlag B f d ⟨5, hi0, hpos⟩ true) ∧
          rayOrientation B q =
            !(rayOrientation B
              (squareCapFlag B f d ⟨5, hi0, hpos⟩ true))
      refine
        ⟨squareAttachFlag B
            (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) true,
          ?_, (rawPoint_segmentFive_end B d hwrap hpos).symm, by simp⟩
      intro h
      have hj := congrArg (fun z : EndpointFlag B => z.1) h
      simp [squareAttachFlag, squareCapFlag] at hj

/-- Any distinct ray at the same positive square-cap corner has the
opposite orientation color. -/
theorem rayOrientation_eq_not_of_squareCap
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q = rawPoint B (squareCapFlag B f d i terminal))
    (hqne : q ≠ squareCapFlag B f d i terminal) :
    rayOrientation B q =
      !(rayOrientation B (squareCapFlag B f d i terminal)) := by
  obtain ⟨r, hrne, hr, hrorient⟩ :=
    exists_oppositeOrientation_at_squareCap B d i terminal
  have hqr : q = r :=
    endpointFlag_eq_of_rawPoint_eq_squareCap_of_ne
      B d i terminal q r hq hr hqne hrne
  simpa only [hqr] using hrorient

@[simp] theorem rayOrientation_otherIsolatedFlag
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    (right : Bool) (i : Fin 4) (terminal : Bool) :
    rayOrientation B
        (PolygonalEndpointIsolatedRays.otherIsolatedFlag
          B v right i terminal) =
      !(rayOrientation B
        (PolygonalEndpointIsolatedRays.isolatedFlag
          B v right i terminal)) := by
  cases right <;> cases terminal <;>
    simp [PolygonalEndpointIsolatedRays.otherIsolatedFlag,
      PolygonalEndpointIsolatedRays.isolatedFlag,
      rayOrientation, boundaryForward, leftBoundaryForward]

/-- The exhaustive isolated-square corner calculation, expressed as an
orientation statement. -/
theorem rayOrientation_eq_not_of_isolated
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    (right : Bool) (i : Fin 4) (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (isolatedFlag B v right i terminal))
    (hqne : q ≠ isolatedFlag B v right i terminal) :
    rayOrientation B q =
      !(rayOrientation B
        (isolatedFlag B v right i terminal)) := by
  cases right
  · rcases endpointFlag_eq_isolatedSquare_or_other
      B v i terminal q hq with h | h
    · exact False.elim (hqne h)
    · subst q
      exact rayOrientation_otherIsolatedFlag B v false i terminal
  · rcases endpointFlag_eq_isolatedCap_or_other
      B v i terminal q hq with h | h
    · exact False.elim (hqne h)
    · subst q
      exact rayOrientation_otherIsolatedFlag B v true i terminal

/-! ## The orientation theorem for an arbitrary raw polygon corner -/

/-- In every raw polygonal cell, its two distinct boundary occurrences at
one endpoint have opposite orientation colors.  This single theorem
collects the exhaustive calculations for square attachments, rectangular
bands, subdivided cap bases, cap radial legs, square-cap pieces, and
isolated squares. -/
theorem rayOrientation_eq_not_of_rawPoint
    (B : RibbonBlueprint G)
    (p q : EndpointFlag B)
    (hq : rawPoint B q = rawPoint B p)
    (hqne : q ≠ p) :
    rayOrientation B q = !(rayOrientation B p) := by
  rcases p with ⟨j, right, terminal⟩
  rcases j with d | j
  · cases right
    · exact
        rayOrientation_eq_not_of_squareAttach
          B d terminal q hq hqne
    · exact
        rayOrientation_eq_not_of_bandAttach
          B d terminal q hq hqne
  · rcases j with j | j
    · rcases j with ⟨f, d⟩
      rcases d with ⟨d, hd⟩
      subst f
      cases right
      · exact
          rayOrientation_eq_not_of_bandLong
            B d terminal q hq hqne
      · let fd :
            RibbonCellComplex.FaceDart B.rotationSystem
              (B.rotationSystem.faceOf d) :=
          ⟨d, rfl⟩
        let i := capBaseZeroPiece B fd
        have hp :
            ((Sum.inr (Sum.inl
                ⟨B.rotationSystem.faceOf d, fd⟩),
              true, terminal) : EndpointFlag B) =
              capBaseFlag B (B.rotationSystem.faceOf d)
                fd i terminal := by
          simp [fd, i, capBaseFlag, capBaseIndex,
            capBaseZeroPiece]
        rw [hp] at hq hqne ⊢
        exact
          rayOrientation_eq_not_of_capBase
            B (B.rotationSystem.faceOf d) fd i terminal q hq hqne
    · rcases j with j | j
      · rcases j with ⟨f, d, i⟩
        cases right
        · exact
            rayOrientation_eq_not_of_squareCap
              B d i terminal q hq hqne
        · let k : CapBasePiece B d :=
            ⟨(i : Fin 6), i.property.2⟩
          have hi : (i : Fin 6) ≠ 0 := i.property.1
          have hp :
              ((Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)),
                true, terminal) : EndpointFlag B) =
                capBaseFlag B f d k terminal := by
            simp [k, capBaseFlag, capBaseIndex, hi]
          rw [hp] at hq hqne ⊢
          exact
            rayOrientation_eq_not_of_capBase
              B f d k terminal q hq hqne
      · rcases j with j | j
        · rcases j with ⟨f, d⟩
          cases right
          · cases terminal
            · exact
                rayOrientation_eq_not_of_capRightApex
                  B f d q hq hqne
            · exact
                rayOrientation_eq_not_of_capRightBase
                  B f d q hq hqne
          · let e :=
              CapCombinatorics.successor B.rotationSystem f d
            have hp :
                ((Sum.inr (Sum.inr (Sum.inr
                    (Sum.inl ⟨f, d⟩))),
                  true, terminal) : EndpointFlag B) =
                  capLeftFlag B f e terminal := by
              simp [e, capLeftFlag]
            rw [hp] at hq hqne ⊢
            cases terminal
            · exact
                rayOrientation_eq_not_of_capLeftApex
                  B f e q hq hqne
            · exact
                rayOrientation_eq_not_of_capLeftBase
                  B f e q hq hqne
        · rcases j with ⟨v, i⟩
          exact
            rayOrientation_eq_not_of_isolated
              B v right i terminal q hq hqne

private theorem cross_real_mul
    (a w : ℂ) (r : ℝ) :
    ((starRingEnd ℂ ((r : ℂ) * a)) * w).im =
      r * ((starRingEnd ℂ a) * w).im := by
  simp [map_mul, Complex.mul_im]
  ring

/-- Distinct boundary rays based at the same raw polygon point cannot have
positive-real derivative ratio.  Equivalently, the principal argument of
their ratio is nonzero. -/
theorem rayDerivative_ratio_arg_ne_zero_of_rawPoint
    (B : RibbonBlueprint G) (p q : EndpointFlag B)
    (hpq : rawPoint B q = rawPoint B p)
    (hne : q ≠ p) :
    Complex.arg
        ((rayDerivative B p)⁻¹ * rayDerivative B q) ≠ 0 := by
  intro harg
  let z : ℂ := (rayDerivative B p)⁻¹ * rayDerivative B q
  have hzarg : Complex.arg z = 0 := harg
  have hzparts : 0 ≤ z.re ∧ z.im = 0 :=
    Complex.arg_eq_zero_iff.mp hzarg
  have hz0 : z ≠ 0 :=
    mul_ne_zero (inv_ne_zero (rayDerivative_ne_zero B p))
      (rayDerivative_ne_zero B q)
  have hzre0 : z.re ≠ 0 := by
    intro hzre
    apply hz0
    apply Complex.ext
    · simpa using hzre
    · simpa using hzparts.2
  have hzre : 0 < z.re :=
    lt_of_le_of_ne hzparts.1 (Ne.symm hzre0)
  have hzreal : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hzparts.2
  have hderiv :
      rayDerivative B q = (z.re : ℂ) * rayDerivative B p := by
    rw [← hzreal]
    dsimp only [z]
    field_simp [rayDerivative_ne_zero B p]
  have hcross :
      interiorCross B q = z.re * interiorCross B p := by
    unfold interiorCross
    rw [hpq, hderiv]
    exact cross_real_mul _ _ _
  have horient :=
    rayOrientation_eq_not_of_rawPoint B p q hpq hne
  cases hp : rayOrientation B p with
  | false =>
      have hq : rayOrientation B q = true := by
        simpa [hp] using horient
      have hqpos : 0 < interiorCross B q :=
        (interiorCross_pos_iff_orientation B q).2 hq
      have hpnonpos : interiorCross B p ≤ 0 :=
        le_of_not_gt fun hpgt =>
          Bool.noConfusion
            ((interiorCross_pos_iff_orientation B p).1 hpgt
              |>.symm.trans hp)
      rw [hcross] at hqpos
      exact
        (not_lt_of_ge
          (mul_nonpos_of_nonneg_of_nonpos hzre.le hpnonpos)) hqpos
  | true =>
      have hp' : rayOrientation B p = true := hp
      have hppos : 0 < interiorCross B p :=
        (interiorCross_pos_iff_orientation B p).2 hp'
      have hqfalse : rayOrientation B q = false := by
        simpa [hp] using horient
      have hqnonpos : interiorCross B q ≤ 0 :=
        le_of_not_gt fun hqgt =>
          Bool.noConfusion
            ((interiorCross_pos_iff_orientation B q).1 hqgt
              |>.symm.trans hqfalse)
      rw [hcross] at hqnonpos
      exact (not_lt_of_ge hqnonpos) (mul_pos hzre hppos)

/-- Every genuine raw sector has nonzero directed argument: its two
boundary rays are distinct and based at the same raw polygon point. -/
theorem sectorRatio_arg_ne_zero
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    Complex.arg
        (PolygonalEndpointAngles.sectorRatio B hregular r) ≠ 0 := by
  apply rayDerivative_ratio_arg_ne_zero_of_rawPoint B
  · exact PolygonalEndpointAngles.rawPoint_turn_eq B hregular r
  · intro h
    apply turnRay_ne B hregular r
    rcases r with ⟨x, p⟩
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (Subtype.ext h)

/-- Turning within a raw polygon sector reverses its orientation color. -/
@[simp] theorem vertexRayOrientation_turnRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    vertexRayOrientation B (turnRay B hregular r) =
      !(vertexRayOrientation B r) := by
  apply rayOrientation_eq_not_of_rawPoint B
  · exact PolygonalEndpointAngles.rawPoint_turn_eq B hregular r
  · intro h
    apply turnRay_ne B hregular r
    rcases r with ⟨x, p⟩
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (Subtype.ext h)

/-- Crossing a side and then turning within the next raw sector preserves
the directed-link orientation. -/
@[simp] theorem vertexRayOrientation_nextRay
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    vertexRayOrientation B (nextRay B hregular r) =
      vertexRayOrientation B r := by
  unfold nextRay
  rw [vertexRayOrientation_turnRay,
    vertexRayOrientation_acrossRay]
  cases vertexRayOrientation B r <;> rfl

end PolygonalEndpointOrientation
end SdpBounds
