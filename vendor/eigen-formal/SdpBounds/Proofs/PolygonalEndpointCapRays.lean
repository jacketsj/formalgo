import SdpBounds.Proofs.PolygonalEndpointIsolatedRays

/-!
# Endpoint rays of polygonal cap triangles

This file computes the two radial rays at the apex of every cap triangle.
The subdivided-base calculation is kept in a later section: unlike an
ordinary triangle side, its active pieces depend on which of the six
explicit boundary-segment lengths vanish.
-/

namespace SdpBounds
namespace PolygonalEndpointCapRays

open Multigraph
open PolygonalSurfaceQuotient
open PolygonalGlueClosed
open PolygonalEndpointCombinatorics
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

private def rawCellKind (B : RibbonBlueprint G) :
    RawCell B → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

private def rawCapFace (B : RibbonBlueprint G) :
    RawCell B → Option B.rotationSystem.Face
  | Sum.inr (Sum.inr (Sum.inl p)) => some p.1
  | _ => none

private def rawCapDart (B : RibbonBlueprint G) :
    RawCell B → Option G.Dart
  | Sum.inr (Sum.inr (Sum.inl p)) => some p.2.1
  | _ => none

private noncomputable def rawCapCoordOne
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inr (Sum.inr (Sum.inl p)) => p.2.2.1 1
  | _ => 0

/-- The occurrence of the right radial leg of a cap triangle. -/
def capRightFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (terminal : Bool) :
    EndpointFlag B :=
  (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))),
    false, terminal)

/-- The occurrence of the left radial leg of a cap triangle.  It is the
right-hand occurrence of the seam whose first triangle is the predecessor
of `d`. -/
def capLeftFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (terminal : Bool) :
    EndpointFlag B :=
  (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl
        ⟨f, (CapCombinatorics.successor
          B.rotationSystem f).symm d⟩))),
    true, terminal)

@[simp]
theorem rawPoint_capRightFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (terminal : Bool) :
    rawPoint B (capRightFlag B f d terminal) =
      rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d
          (glueEndpointParam B
            (Sum.inr (Sum.inr (Sum.inr
              (Sum.inl ⟨f, d⟩)))) terminal)) :=
  rfl

@[simp]
theorem rawPoint_capLeftFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (terminal : Bool) :
    rawPoint B (capLeftFlag B f d terminal) =
      rawCapTriangle B f d
        (CapMetricGluing.faceLeftLeg B f d
          (glueEndpointParam B
            (Sum.inr (Sum.inr (Sum.inr
              (Sum.inl
                ⟨f, (CapCombinatorics.successor
                  B.rotationSystem f).symm d⟩)))) terminal)) := by
  simp only [capLeftFlag, rawPoint, glueSide, glueRight,
    Equiv.apply_symm_apply]
  rw [show
    (CapCombinatorics.successor B.rotationSystem f)
        ((CapCombinatorics.successor B.rotationSystem f).symm d) = d by
      exact
        (CapCombinatorics.successor
          B.rotationSystem f).apply_symm_apply d]

/-- The two radial leg occurrences meet at the apex. -/
theorem rawPoint_capLeftFlag_apex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    rawPoint B (capLeftFlag B f d false) =
      rawPoint B (capRightFlag B f d false) := by
  rw [rawPoint_capLeftFlag, rawPoint_capRightFlag]
  apply congrArg
  apply Subtype.ext
  ext j
  fin_cases j <;>
    simp [capLeftFlag, capRightFlag, rawPoint,
      glueSide, glueLeft, glueRight,
      glueEndpointParam, glueLength,
      CapMetricGluing.faceLeftLeg,
      CapMetricGluing.faceRightLeg,
      CapMetricGluing.leftLeg, CapMetricGluing.rightLeg,
      AffineMap.lineMap_apply_module',
      CapCombinatorics.successor]

theorem capLeftFlag_apex_ne_right
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    capLeftFlag B f d false ≠ capRightFlag B f d false := by
  intro h
  have hb := congrArg
    (fun p : EndpointFlag B => p.2.1) h
  simp [capLeftFlag, capRightFlag] at hb

/-- A terminal radial parameter is a base vertex rather than the apex. -/
private theorem radial_terminal_ne_apex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (right : Bool) :
    rawPoint B
        (if right then capLeftFlag B f d true
          else capRightFlag B f d true) ≠
      rawPoint B (capRightFlag B f d false) := by
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  have htri :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hheight :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  cases right
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro h
    rw [rawPoint_capRightFlag, rawPoint_capRightFlag] at h
    have hy := congrArg (rawCapCoordOne B) h
    simp [rawCapCoordOne, rawCapTriangle,
      glueEndpointParam, glueLength,
      CapMetricGluing.faceRightLeg,
      CapMetricGluing.rightLeg,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_one,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex,
      ne_of_gt hR] at hy
    linarith
  · simp only [↓reduceIte]
    intro h
    rw [rawPoint_capLeftFlag, rawPoint_capRightFlag] at h
    have hy := congrArg (rawCapCoordOne B) h
    simp [rawCapCoordOne, rawCapTriangle,
      glueEndpointParam, glueLength,
      CapMetricGluing.faceLeftLeg,
      CapMetricGluing.faceRightLeg,
      CapMetricGluing.leftLeg, CapMetricGluing.rightLeg,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_one,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.apex,
      ne_of_gt hR] at hy
    linarith

/-- Every marked base endpoint has height zero, whereas the apex has
strictly positive height. -/
private theorem capBaseEndpoint_ne_apex
    (B : RibbonBlueprint G)
    (f' : B.rotationSystem.Face)
    (e : FaceDart B.rotationSystem f')
    (i : Fin 6) (t : SegmentParam B e i)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    rawCapTriangle B f' e
        (capBaseSegment B f' e i t) ≠
      rawPoint B (capRightFlag B f d false) := by
  intro h
  rw [rawPoint_capRightFlag] at h
  have hy := congrArg (rawCapCoordOne B) h
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  have htri :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hheight :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  simp [rawCapCoordOne, rawCapTriangle, capBaseSegment,
    CapMetricGluing.faceRightLeg, CapMetricGluing.rightLeg,
    glueEndpointParam, glueLength,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_one,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase,
    IsoscelesCapTriangle.apex,
    ne_of_gt hR] at hy
  linarith

/-- The only endpoint flags representing the apex of a fixed cap triangle
are its right and left radial legs. -/
theorem endpointFlag_eq_capRightApex_or_left
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (capRightFlag B f d false)) :
    q = capRightFlag B f d false ∨
      q = capLeftFlag B f d false := by
  have hq' := hq
  rw [rawPoint_capRightFlag] at hq'
  rcases q with ⟨j, right, terminal⟩
  rcases j with e | j
  · have hk := congrArg (rawCellKind B) hq'
    cases right <;>
      norm_num [rawCellKind, rawPoint, capRightFlag,
        glueSide, glueLeft, glueRight,
        rawSquare, rawBand, rawCapTriangle] at hk <;> omega
  · rcases j with j | j
    · rcases j with ⟨f', e⟩
      cases right
      · have hk := congrArg (rawCellKind B) hq'
        norm_num [rawCellKind, rawPoint, capRightFlag,
          glueSide, glueLeft, rawBand, rawCapTriangle] at hk <;>
          omega
      · exact False.elim
          (capBaseEndpoint_ne_apex B f' e 0
            (glueEndpointParam B
              (Sum.inr (Sum.inl ⟨f', e⟩)) terminal)
            f d hq)
    · rcases j with j | j
      · rcases j with ⟨f', e, i⟩
        cases right
        · have hk := congrArg (rawCellKind B) hq'
          norm_num [rawCellKind, rawPoint, capRightFlag,
            glueSide, glueLeft, rawSquare, rawCapTriangle] at hk <;>
            omega
        · exact False.elim
            (capBaseEndpoint_ne_apex B f' e i
              (glueEndpointParam B
                (Sum.inr (Sum.inr (Sum.inl
                  ⟨f', e, i⟩))) terminal)
              f d hq)
      · rcases j with j | j
        · rcases j with ⟨f', e⟩
          cases right
          · have hf := congrArg (rawCapFace B) hq'
            have he := congrArg (rawCapDart B) hq'
            simp [rawCapFace, rawCapDart, rawCapTriangle,
              rawPoint, capRightFlag, glueSide, glueLeft] at hf he
            subst f'
            have hed : e = d := Subtype.ext he
            subst e
            cases terminal
            · left
              rfl
            · exact False.elim
                (radial_terminal_ne_apex B f d false hq)
          · have hf := congrArg (rawCapFace B) hq'
            have he := congrArg (rawCapDart B) hq'
            simp [rawCapFace, rawCapDart, rawCapTriangle,
              rawPoint, capRightFlag, glueSide, glueRight] at hf he
            subst f'
            have hed :
                CapCombinatorics.successor
                    B.rotationSystem f e = d :=
              Subtype.ext he
            have epred :
                e =
                  (CapCombinatorics.successor
                    B.rotationSystem f).symm d := by
              rw [← hed]
              exact
                ((CapCombinatorics.successor
                  B.rotationSystem f).symm_apply_apply e).symm
            subst e
            cases terminal
            · right
              rfl
            · exact False.elim
                (radial_terminal_ne_apex B f d true hq)
        · rcases j with ⟨v, i⟩
          have hk := congrArg (rawCellKind B) hq'
          cases right <;>
            norm_num [rawCellKind, rawPoint, capRightFlag,
              glueSide, glueLeft, glueRight,
              rawSquare, rawIsolatedCap, rawCapTriangle] at hk <;>
            omega

/-- The two explicit radial flags, bundled as rays of the apex sector. -/
noncomputable def capApexRay
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (side : Bool) :
    PolygonalEndpointLink.SectorRay B
      (incidentOfFlag B (capRightFlag B f d false)) :=
  if side then
    ⟨capLeftFlag B f d false,
      rawPoint_capLeftFlag_apex B f d⟩
  else
    ⟨capRightFlag B f d false, rfl⟩

/-- The endpoint rays at a cap-triangle apex are equivalent to `Bool`. -/
noncomputable def capApexRayEquivBool
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    PolygonalEndpointLink.SectorRay B
        (incidentOfFlag B (capRightFlag B f d false)) ≃ Bool := by
  classical
  refine
    { toFun := fun r =>
        if r.1 = capRightFlag B f d false then false else true
      invFun := capApexRay B f d
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    obtain h | h :=
      endpointFlag_eq_capRightApex_or_left
        B f d r.1 r.property
    · have hr :
          r = ⟨capRightFlag B f d false, rfl⟩ :=
        Subtype.ext h
      subst r
      simp [capApexRay]
    · have hne := capLeftFlag_apex_ne_right B f d
      have hr :
          r = ⟨capLeftFlag B f d false,
            rawPoint_capLeftFlag_apex B f d⟩ :=
        Subtype.ext h
      subst r
      simp [capApexRay, hne]
  · intro side
    cases side
    · simp [capApexRay]
    · simp [capApexRay, capLeftFlag_apex_ne_right B f d]

theorem card_sectorRay_incident_capApex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Fintype.card
        (PolygonalEndpointLink.SectorRay B
          (incidentOfFlag B (capRightFlag B f d false))) = 2 := by
  rw [Fintype.card_congr (capApexRayEquivBool B f d)]
  decide

/-! ## Uniform indexing of the subdivided base -/

/-- A positive-length piece of the six-piece subdivision of one cap base.
Index zero is always present; indices one through five are present exactly
when their displayed geometric length is positive. -/
abbrev CapBasePiece
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f) :=
  {i : Fin 6 // 0 < segmentLength B d i}

noncomputable instance capBasePieceFintype
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f) :
    Fintype (CapBasePiece B d) :=
  Fintype.ofFinite _

/-- The gluing-family index attached to an active cap-base piece. -/
noncomputable def capBaseIndex
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d) :
    GlueIndex B :=
  if h : (i : Fin 6) = 0 then
    Sum.inr (Sum.inl ⟨f, d⟩)
  else
    Sum.inr (Sum.inr (Sum.inl
      ⟨f, d, ⟨i, h, i.property⟩⟩))

/-- The zero or terminal arclength parameter of an active cap-base
piece, expressed directly in that piece’s interval. -/
noncomputable def capBaseEndpointParam
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    SegmentParam B d i :=
  if terminal then
    ⟨segmentLength B d i, i.property.le, le_rfl⟩
  else
    ⟨0, le_rfl, i.property.le⟩

/-- Endpoint flag of one active marked cap-base interval. -/
noncomputable def capBaseFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    EndpointFlag B :=
  (capBaseIndex B f d i, true, terminal)

@[simp]
theorem rawPoint_capBaseFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    rawPoint B (capBaseFlag B f d i terminal) =
      rawCapTriangle B f d
        (capBaseSegment B f d i
          (capBaseEndpointParam B d i terminal)) := by
  by_cases hi : (i : Fin 6) = 0
  · have hip :
        i = ⟨0, by simp [segmentLength]⟩ :=
      Subtype.ext hi
    subst i
    cases terminal <;>
      rfl
  · have hindex :
        capBaseIndex B f d i =
          Sum.inr (Sum.inr (Sum.inl
            ⟨f, d, ⟨i, hi, i.property⟩⟩)) := by
      simp [capBaseIndex, hi]
    rw [show
      capBaseFlag B f d i terminal =
          (Sum.inr (Sum.inr (Sum.inl
            ⟨f, d, ⟨i, hi, i.property⟩⟩)),
            true, terminal) by
        simp [capBaseFlag, hindex]]
    cases terminal <;>
      rfl

/-- Arclength coordinate of a cap-base endpoint measured from its left
base vertex. -/
noncomputable def capBaseEndpointPosition
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) : ℝ :=
  segmentOffset B d i +
    if terminal then segmentLength B d i else 0

theorem capBaseEndpointParam_value
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    (capBaseEndpointParam B d i terminal : ℝ) =
      if terminal then segmentLength B d i else 0 := by
  cases terminal <;>
    rfl

/-- Two active base endpoints in the same cap triangle are the same raw
point exactly when their cumulative arclength positions agree. -/
theorem rawPoint_capBaseFlag_eq_iff_position_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i k : CapBasePiece B d)
    (terminal otherTerminal : Bool) :
    rawPoint B (capBaseFlag B f d i terminal) =
        rawPoint B (capBaseFlag B f d k otherTerminal) ↔
      capBaseEndpointPosition B d i terminal =
        capBaseEndpointPosition B d k otherTerminal := by
  rw [rawPoint_capBaseFlag, rawPoint_capBaseFlag]
  constructor
  · intro h
    have hp :
        capBaseSegment B f d i
            (capBaseEndpointParam B d i terminal) =
          capBaseSegment B f d k
            (capBaseEndpointParam B d k otherTerminal) := by
      have hs :
          (⟨f, d,
              capBaseSegment B f d i
                (capBaseEndpointParam B d i terminal)⟩ :
              CapTriangleCells B) =
            ⟨f, d,
              capBaseSegment B f d k
                (capBaseEndpointParam B d k otherTerminal)⟩ :=
        Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
      have hinner :=
        eq_of_heq ((Sigma.mk.inj_iff).mp hs).2
      exact
        eq_of_heq ((Sigma.mk.inj_iff).mp hinner).2
    have hx := congrArg
      (fun p : CapMetricGluing.FaceTriangle B f d => p.1 0) hp
    have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
    simp only [capBaseSegment,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_zero,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      Fin.isValue, smul_eq_mul] at hx
    rw [capBaseEndpointParam_value,
      capBaseEndpointParam_value] at hx
    unfold capBaseEndpointPosition
    field_simp [ne_of_gt hs] at hx
    linarith
  · intro hpos
    apply congrArg
    apply Subtype.ext
    simp only [capBaseSegment,
      AffineMap.lineMap_apply_module']
    rw [capBaseEndpointParam_value,
      capBaseEndpointParam_value]
    unfold capBaseEndpointPosition at hpos
    rw [hpos]

set_option maxHeartbeats 800000 in
/-- Among the active pieces of a cap base, equal starts or equal ends
belong to the same piece.  Zero-length pieces have already been removed
by the subtype `CapBasePiece`. -/
theorem capBasePiece_eq_of_position_eq_same_terminal
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i k : CapBasePiece B d)
    (terminal : Bool)
    (hpos :
      capBaseEndpointPosition B d i terminal =
        capBaseEndpointPosition B d k terminal) :
    i = k := by
  rcases i with ⟨i, hi⟩
  rcases k with ⟨k, hk⟩
  apply Subtype.ext
  have h₀ := segmentLength_nonneg B d 0
  have h₁ := segmentLength_nonneg B d 1
  have h₂ := segmentLength_nonneg B d 2
  have h₃ := segmentLength_nonneg B d 3
  have h₄ := segmentLength_nonneg B d 4
  have hin0 :=
    RibbonBoundaryGeometry.incomingStart_nonneg B d
  have hin1 :=
    RibbonBoundaryGeometry.incomingStart_le_one B d
  have hnext0 :=
    RibbonBoundaryGeometry.successorEnd_nonneg B d
  have hnext1 :=
    RibbonBoundaryGeometry.successorEnd_le_one B d
  by_cases hgeom :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d <;>
    cases terminal <;> fin_cases i <;> fin_cases k
  all_goals try rfl
  all_goals
    norm_num [capBaseEndpointPosition, segmentOffset,
      segmentLength, hgeom, Fin.ext_iff] at hpos
  all_goals
    norm_num [segmentLength, hgeom, Fin.ext_iff] at hi
  all_goals
    norm_num [segmentLength, hgeom, Fin.ext_iff] at hk
  all_goals
    linarith

/-- Every endpoint flag representing a point on a fixed subdivided cap
base is either an active base-piece endpoint or one of the two terminal
radial legs.  In the base-piece case the exact cumulative arclength
coordinate is preserved. -/
theorem endpointFlag_at_capBase
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (capBaseFlag B f d i terminal)) :
    (∃ (k : CapBasePiece B d) (otherTerminal : Bool),
        q = capBaseFlag B f d k otherTerminal ∧
        capBaseEndpointPosition B d k otherTerminal =
          capBaseEndpointPosition B d i terminal) ∨
      q = capLeftFlag B f d true ∨
      q = capRightFlag B f d true := by
  have hq' := hq
  rw [rawPoint_capBaseFlag] at hq'
  rcases q with ⟨j, right, otherTerminal⟩
  rcases j with e | j
  · have hk := congrArg (rawCellKind B) hq'
    cases right <;>
      norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
        glueRight, rawSquare, rawBand, rawCapTriangle] at hk <;>
      omega
  · rcases j with j | j
    · rcases j with ⟨f', e⟩
      cases right
      · have hk := congrArg (rawCellKind B) hq'
        norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
          rawBand, rawCapTriangle] at hk
        omega
      · have hf := congrArg (rawCapFace B) hq'
        have he := congrArg (rawCapDart B) hq'
        simp [rawCapFace, rawCapDart, rawCapTriangle,
          rawPoint, glueSide, glueRight] at hf he
        subst f'
        have hed : e = d := Subtype.ext he
        subst e
        let k : CapBasePiece B d :=
          ⟨0, by simp [segmentLength]⟩
        left
        refine ⟨k, otherTerminal, ?_, ?_⟩
        · simp [k, capBaseFlag, capBaseIndex]
        · apply
            (rawPoint_capBaseFlag_eq_iff_position_eq
              B f d k i otherTerminal terminal).mp
          simpa [k, capBaseFlag, capBaseIndex] using hq
    · rcases j with j | j
      · rcases j with ⟨f', e, l⟩
        cases right
        · have hk := congrArg (rawCellKind B) hq'
          norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
            rawSquare, rawCapTriangle] at hk
          omega
        · have hf := congrArg (rawCapFace B) hq'
          have he := congrArg (rawCapDart B) hq'
          simp [rawCapFace, rawCapDart, rawCapTriangle,
            rawPoint, glueSide, glueRight] at hf he
          subst f'
          have hed : e = d := Subtype.ext he
          subst e
          let k : CapBasePiece B d :=
            ⟨l, l.property.2⟩
          left
          refine ⟨k, otherTerminal, ?_, ?_⟩
          · have hl : (l : Fin 6) ≠ 0 := l.property.1
            simp [k, capBaseFlag, capBaseIndex, hl]
          · apply
              (rawPoint_capBaseFlag_eq_iff_position_eq
                B f d k i otherTerminal terminal).mp
            have hl : (l : Fin 6) ≠ 0 := l.property.1
            simpa [k, capBaseFlag, capBaseIndex, hl] using hq
      · rcases j with j | j
        · rcases j with ⟨f', e⟩
          cases right
          · have hf := congrArg (rawCapFace B) hq'
            have he := congrArg (rawCapDart B) hq'
            simp [rawCapFace, rawCapDart, rawCapTriangle,
              rawPoint, glueSide, glueLeft] at hf he
            subst f'
            have hed : e = d := Subtype.ext he
            subst e
            cases otherTerminal
            · exact False.elim
                (capBaseEndpoint_ne_apex B f d i
                  (capBaseEndpointParam B d i terminal)
                  f d hq'.symm)
            · exact Or.inr (Or.inr rfl)
          · have hf := congrArg (rawCapFace B) hq'
            have he := congrArg (rawCapDart B) hq'
            simp [rawCapFace, rawCapDart, rawCapTriangle,
              rawPoint, glueSide, glueRight] at hf he
            subst f'
            have hed :
                CapCombinatorics.successor
                    B.rotationSystem f e = d :=
              Subtype.ext he
            have epred :
                e =
                  (CapCombinatorics.successor
                    B.rotationSystem f).symm d := by
              rw [← hed]
              exact
                ((CapCombinatorics.successor
                  B.rotationSystem f).symm_apply_apply e).symm
            subst e
            cases otherTerminal
            · exact False.elim
                (capBaseEndpoint_ne_apex B f d i
                  (capBaseEndpointParam B d i terminal)
                  f d
                  (hq'.symm.trans
                    (rawPoint_capLeftFlag_apex B f d)))
            · exact Or.inr (Or.inl rfl)
        · rcases j with ⟨v, l⟩
          have hk := congrArg (rawCellKind B) hq'
          cases right <;>
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              glueRight, rawSquare, rawIsolatedCap,
              rawCapTriangle] at hk <;>
            omega

/-! ## The left base vertex -/

/-- Index zero is the always-active unit band-side piece. -/
noncomputable def capBaseZeroPiece
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f) :
    CapBasePiece B d :=
  ⟨0, by simp [segmentLength]⟩

/-- The terminal left radial leg is the same raw point as the start of
the zeroth base piece. -/
theorem rawPoint_capLeftTerminal_eq_baseZeroStart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    rawPoint B (capLeftFlag B f d true) =
      rawPoint B
        (capBaseFlag B f d (capBaseZeroPiece B d) false) := by
  rw [rawPoint_capLeftFlag, rawPoint_capBaseFlag]
  apply congrArg
  apply Subtype.ext
  ext j
  fin_cases j <;>
    simp [capBaseZeroPiece, capBaseEndpointParam,
      glueEndpointParam, glueLength,
      capBaseSegment, segmentOffset,
      CapMetricGluing.faceLeftLeg,
      CapMetricGluing.leftLeg,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_zero,
      IsoscelesCapTriangle.toEuclidean_apply_one,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul,
      ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f),
      ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B d)]

/-- The right base vertex is distinct from the left base vertex. -/
theorem capRightTerminal_ne_baseZeroStart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    rawPoint B (capRightFlag B f d true) ≠
      rawPoint B
        (capBaseFlag B f d (capBaseZeroPiece B d) false) := by
  intro h
  rw [rawPoint_capRightFlag, rawPoint_capBaseFlag] at h
  have hx := congrArg
    (fun z : RawCell B =>
      match z with
      | Sum.inr (Sum.inr (Sum.inl p)) => p.2.2.1 0
      | _ => 0) h
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  simp [rawCapTriangle, capBaseZeroPiece,
    capBaseEndpointParam, glueEndpointParam, glueLength,
    capBaseSegment, segmentOffset,
    CapMetricGluing.faceRightLeg,
    CapMetricGluing.rightLeg,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase,
    IsoscelesCapTriangle.apex,
    ne_of_gt hR, ne_of_gt hs] at hx
  linarith

/-- An active base endpoint has arclength position zero only when it is
the start of the zeroth piece. -/
theorem capBaseEndpointPosition_eq_zero
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (k : CapBasePiece B d)
    (terminal : Bool)
    (hpos : capBaseEndpointPosition B d k terminal = 0) :
    k = capBaseZeroPiece B d ∧ terminal = false := by
  change
    segmentOffset B d k +
        (if terminal then segmentLength B d k else 0) = 0 at hpos
  rcases k with ⟨k, hk⟩
  cases terminal
  · simp only [Bool.false_eq_true, if_false, add_zero] at hpos
    refine ⟨?_, rfl⟩
    apply Subtype.ext
    change k = 0
    by_contra hk0
    have hzero : segmentLength B d 0 = 1 := by
      simp [segmentLength]
    have h₀ := segmentLength_nonneg B d 0
    have h₁ := segmentLength_nonneg B d 1
    have h₂ := segmentLength_nonneg B d 2
    have h₃ := segmentLength_nonneg B d 3
    have h₄ := segmentLength_nonneg B d 4
    have hoffpos : 0 < segmentOffset B d k := by
      fin_cases k <;>
        simp_all [segmentOffset, Fin.ext_iff] <;>
        linarith
    linarith
  · norm_num at hpos
    have hoff := segmentOffset_nonneg B d k
    linarith

/-- Every noninitial active base piece has an active predecessor whose
terminal endpoint is its initial endpoint. -/
theorem exists_capBasePredecessor
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (hi : i ≠ capBaseZeroPiece B d) :
    ∃ k : CapBasePiece B d,
      capBaseEndpointPosition B d k true =
        capBaseEndpointPosition B d i false := by
  rcases i with ⟨i, hactive⟩
  fin_cases i
  · exact False.elim (hi (Subtype.ext (by rfl)))
  · refine ⟨capBaseZeroPiece B d, ?_⟩
    simp [capBaseEndpointPosition, capBaseZeroPiece,
      segmentOffset, segmentLength]
  · by_cases h₁ : 0 < segmentLength B d 1
    · let k : CapBasePiece B d := ⟨1, h₁⟩
      refine ⟨k, ?_⟩
      simp [k, capBaseEndpointPosition, segmentOffset]
    · have hz : segmentLength B d 1 = 0 := by
        have hn := segmentLength_nonneg B d 1
        linarith
      refine ⟨capBaseZeroPiece B d, ?_⟩
      simp [capBaseEndpointPosition, capBaseZeroPiece,
        segmentOffset, hz]
  · have h₂ : 0 < segmentLength B d 2 := by
      by_cases hgeom :
          RibbonBoundaryGeometry.successorEnd B d ≤
            RibbonBoundaryGeometry.incomingStart B d
      · simp [segmentLength, hgeom] at hactive
      · simp [segmentLength, hgeom]
    let k : CapBasePiece B d := ⟨2, h₂⟩
    refine ⟨k, ?_⟩
    simp [k, capBaseEndpointPosition, segmentOffset]
  · have h₃ : 0 < segmentLength B d 3 := by
      by_cases hgeom :
          RibbonBoundaryGeometry.successorEnd B d ≤
            RibbonBoundaryGeometry.incomingStart B d
      · simp [segmentLength, hgeom] at hactive
      · simp [segmentLength, hgeom]
    let k : CapBasePiece B d := ⟨3, h₃⟩
    refine ⟨k, ?_⟩
    simp [k, capBaseEndpointPosition, segmentOffset]
  · have h₄ : 0 < segmentLength B d 4 := by
      by_cases hgeom :
          RibbonBoundaryGeometry.successorEnd B d ≤
            RibbonBoundaryGeometry.incomingStart B d
      · simp [segmentLength, hgeom] at hactive
      · simp [segmentLength, hgeom]
    let k : CapBasePiece B d := ⟨4, h₄⟩
    refine ⟨k, ?_⟩
    simp [k, capBaseEndpointPosition, segmentOffset]

/-- At the terminal endpoint of an active base piece, either the next
active piece begins or the cap base itself ends. -/
theorem exists_capBaseSuccessor_or_end
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d) :
    (∃ k : CapBasePiece B d,
        capBaseEndpointPosition B d k false =
          capBaseEndpointPosition B d i true) ∨
      capBaseEndpointPosition B d i true =
        RibbonBoundaryGeometry.faceStepLength B d := by
  rcases i with ⟨i, hactive⟩
  fin_cases i
  · by_cases h₁ : 0 < segmentLength B d 1
    · left
      let k : CapBasePiece B d := ⟨1, h₁⟩
      refine ⟨k, ?_⟩
      simp [k, capBaseEndpointPosition, segmentOffset]
    · have hz₁ : segmentLength B d 1 = 0 := by
        have hn := segmentLength_nonneg B d 1
        linarith
      by_cases h₂ : 0 < segmentLength B d 2
      · left
        let k : CapBasePiece B d := ⟨2, h₂⟩
        refine ⟨k, ?_⟩
        simp [k, capBaseEndpointPosition, segmentOffset, hz₁]
      · right
        have hz₂ : segmentLength B d 2 = 0 := by
          have hn := segmentLength_nonneg B d 2
          linarith
        have hgeom :
            RibbonBoundaryGeometry.successorEnd B d ≤
              RibbonBoundaryGeometry.incomingStart B d := by
          by_contra hn
          have : segmentLength B d 2 = 1 := by
            simp [segmentLength, hn]
          linarith
        have hgap :
            RibbonBoundaryGeometry.incomingStart B d -
              RibbonBoundaryGeometry.successorEnd B d = 0 := by
          simpa [segmentLength, hgeom] using hz₁
        rw [← sum_segmentLength B d]
        simp [capBaseEndpointPosition, segmentOffset,
          segmentLength, hgeom, hgap, hz₁, hz₂,
          Fin.sum_univ_succ]
  · by_cases h₂ : 0 < segmentLength B d 2
    · left
      let k : CapBasePiece B d := ⟨2, h₂⟩
      refine ⟨k, ?_⟩
      simp [k, capBaseEndpointPosition, segmentOffset]
    · right
      have hgeom :
          RibbonBoundaryGeometry.successorEnd B d ≤
            RibbonBoundaryGeometry.incomingStart B d := by
        by_contra hn
        have : segmentLength B d 2 = 1 := by
          simp [segmentLength, hn]
        linarith
      rw [← sum_segmentLength B d]
      simp [capBaseEndpointPosition, segmentOffset,
        segmentLength, hgeom, Fin.sum_univ_succ]
  · left
    have h₃ : 0 < segmentLength B d 3 := by
      by_cases hgeom :
          RibbonBoundaryGeometry.successorEnd B d ≤
            RibbonBoundaryGeometry.incomingStart B d
      · simp [segmentLength, hgeom] at hactive
      · simp [segmentLength, hgeom]
    let k : CapBasePiece B d := ⟨3, h₃⟩
    refine ⟨k, ?_⟩
    simp [k, capBaseEndpointPosition, segmentOffset]
  · left
    have h₄ : 0 < segmentLength B d 4 := by
      by_cases hgeom :
          RibbonBoundaryGeometry.successorEnd B d ≤
            RibbonBoundaryGeometry.incomingStart B d
      · simp [segmentLength, hgeom] at hactive
      · simp [segmentLength, hgeom]
    let k : CapBasePiece B d := ⟨4, h₄⟩
    refine ⟨k, ?_⟩
    simp [k, capBaseEndpointPosition, segmentOffset]
  · by_cases h₅ : 0 < segmentLength B d 5
    · left
      let k : CapBasePiece B d := ⟨5, h₅⟩
      refine ⟨k, ?_⟩
      simp [k, capBaseEndpointPosition, segmentOffset]
    · right
      have hz₅ : segmentLength B d 5 = 0 := by
        have hn := segmentLength_nonneg B d 5
        linarith
      rw [← sum_segmentLength B d]
      simp [capBaseEndpointPosition, segmentOffset, hz₅,
        Fin.sum_univ_succ] <;> ring
  · right
    rw [← sum_segmentLength B d]
    simp [capBaseEndpointPosition, segmentOffset,
      Fin.sum_univ_succ] <;> ring

/-- The terminal endpoint of some active base piece is the full cap-base
arclength. -/
theorem exists_capBasePiece_at_end
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f) :
    ∃ i : CapBasePiece B d,
      capBaseEndpointPosition B d i true =
        RibbonBoundaryGeometry.faceStepLength B d := by
  by_cases hgeom :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d
  · by_cases h₁ : 0 < segmentLength B d 1
    · let i : CapBasePiece B d := ⟨1, h₁⟩
      refine ⟨i, ?_⟩
      rw [← sum_segmentLength B d]
      simp [i, capBaseEndpointPosition, segmentOffset,
        segmentLength, hgeom, Fin.sum_univ_succ] <;> ring
    · have hz₁ : segmentLength B d 1 = 0 := by
        have hn := segmentLength_nonneg B d 1
        linarith
      have hgap :
          RibbonBoundaryGeometry.incomingStart B d -
            RibbonBoundaryGeometry.successorEnd B d = 0 := by
        simpa [segmentLength, hgeom] using hz₁
      refine ⟨capBaseZeroPiece B d, ?_⟩
      rw [← sum_segmentLength B d]
      simp [capBaseZeroPiece, capBaseEndpointPosition,
        segmentOffset, segmentLength, hgeom, hgap,
        Fin.sum_univ_succ]
  · by_cases h₅ : 0 < segmentLength B d 5
    · let i : CapBasePiece B d := ⟨5, h₅⟩
      refine ⟨i, ?_⟩
      rw [← sum_segmentLength B d]
      simp [i, capBaseEndpointPosition, segmentOffset,
        Fin.sum_univ_succ] <;> ring
    · have hz₅ : segmentLength B d 5 = 0 := by
        have hn := segmentLength_nonneg B d 5
        linarith
      have h₄ : 0 < segmentLength B d 4 := by
        simp [segmentLength, hgeom]
      let i : CapBasePiece B d := ⟨4, h₄⟩
      refine ⟨i, ?_⟩
      rw [← sum_segmentLength B d]
      simp [i, capBaseEndpointPosition, segmentOffset, hz₅,
        Fin.sum_univ_succ] <;> ring

/-- A base endpoint at full arclength is the terminal point of the right
radial leg. -/
theorem rawPoint_capRightTerminal_eq_of_position_eq_end
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool)
    (hpos :
      capBaseEndpointPosition B d i terminal =
        RibbonBoundaryGeometry.faceStepLength B d) :
    rawPoint B (capRightFlag B f d true) =
      rawPoint B (capBaseFlag B f d i terminal) := by
  rw [rawPoint_capRightFlag, rawPoint_capBaseFlag]
  apply congrArg
  apply Subtype.ext
  simp only [CapMetricGluing.faceRightLeg,
    CapMetricGluing.rightLeg, capBaseSegment,
    glueEndpointParam, glueLength,
    AffineMap.lineMap_apply_module']
  rw [capBaseEndpointParam_value]
  unfold capBaseEndpointPosition at hpos
  rw [hpos]
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  simp [ne_of_gt hR, ne_of_gt hs]

/-- A base endpoint is the left radial endpoint exactly at arclength
zero. -/
theorem rawPoint_capLeftTerminal_eq_iff_position_eq_zero
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    rawPoint B (capLeftFlag B f d true) =
        rawPoint B (capBaseFlag B f d i terminal) ↔
      capBaseEndpointPosition B d i terminal = 0 := by
  constructor
  · intro h
    have hbase :
        rawPoint B (capBaseFlag B f d i terminal) =
          rawPoint B
            (capBaseFlag B f d (capBaseZeroPiece B d) false) :=
      h.symm.trans
        (rawPoint_capLeftTerminal_eq_baseZeroStart B f d)
    have hpos :=
      (rawPoint_capBaseFlag_eq_iff_position_eq
        B f d i (capBaseZeroPiece B d) terminal false).mp hbase
    simpa [capBaseEndpointPosition, capBaseZeroPiece,
      segmentOffset] using hpos
  · intro hpos
    obtain ⟨rfl, rfl⟩ :=
      capBaseEndpointPosition_eq_zero B d i terminal hpos
    exact rawPoint_capLeftTerminal_eq_baseZeroStart B f d

/-- A base endpoint is the right radial endpoint exactly at full cap-base
arclength. -/
theorem rawPoint_capRightTerminal_eq_iff_position_eq_end
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    rawPoint B (capRightFlag B f d true) =
        rawPoint B (capBaseFlag B f d i terminal) ↔
      capBaseEndpointPosition B d i terminal =
        RibbonBoundaryGeometry.faceStepLength B d := by
  constructor
  · intro h
    rw [rawPoint_capRightFlag, rawPoint_capBaseFlag] at h
    have hp :
        CapMetricGluing.faceRightLeg B f d
            (glueEndpointParam B
              (Sum.inr (Sum.inr (Sum.inr
                (Sum.inl ⟨f, d⟩)))) true) =
          capBaseSegment B f d i
            (capBaseEndpointParam B d i terminal) := by
      have hs :
          (⟨f, d,
              CapMetricGluing.faceRightLeg B f d
                (glueEndpointParam B
                  (Sum.inr (Sum.inr (Sum.inr
                    (Sum.inl ⟨f, d⟩)))) true)⟩ :
              CapTriangleCells B) =
            ⟨f, d,
              capBaseSegment B f d i
                (capBaseEndpointParam B d i terminal)⟩ :=
        Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
      have hinner :=
        eq_of_heq ((Sigma.mk.inj_iff).mp hs).2
      exact
        eq_of_heq ((Sigma.mk.inj_iff).mp hinner).2
    have hx := congrArg
      (fun p : CapMetricGluing.FaceTriangle B f d => p.1 0) hp
    have hR := RibbonBoundaryGeometry.capRadius_pos B f
    have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
    simp only [CapMetricGluing.faceRightLeg,
      CapMetricGluing.rightLeg, capBaseSegment,
      glueEndpointParam, glueLength,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_zero,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      Fin.isValue, smul_eq_mul] at hx
    rw [capBaseEndpointParam_value] at hx
    unfold capBaseEndpointPosition
    field_simp [ne_of_gt hR, ne_of_gt hs] at hx
    norm_num at hx
    rcases hx with hx | hx <;> linarith
  · exact rawPoint_capRightTerminal_eq_of_position_eq_end
      B f d i terminal

/-- Full base arclength can only be the terminal endpoint of an active
piece. -/
theorem terminal_eq_true_of_capBaseEndpointPosition_eq_end
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool)
    (hpos :
      capBaseEndpointPosition B d i terminal =
        RibbonBoundaryGeometry.faceStepLength B d) :
    terminal = true := by
  cases terminal
  · simp [capBaseEndpointPosition] at hpos
    have hle := segmentOffset_add_length_le B d i
    have hi := i.property
    linarith
  · rfl

/-- At a fixed cap-base corner there is at most one endpoint flag other
than a chosen base-piece flag. -/
theorem endpointFlag_eq_of_rawPoint_eq_capBase_of_ne
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool)
    (q r : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (capBaseFlag B f d i terminal))
    (hr :
      rawPoint B r =
        rawPoint B (capBaseFlag B f d i terminal))
    (hqne : q ≠ capBaseFlag B f d i terminal)
    (hrne : r ≠ capBaseFlag B f d i terminal) :
    q = r := by
  obtain hqbase | hqleft | hqright :=
    endpointFlag_at_capBase B f d i terminal q hq
  · obtain ⟨k, tq, hqflag, hqpos⟩ := hqbase
    obtain hrbase | hrleft | hrright :=
      endpointFlag_at_capBase B f d i terminal r hr
    · obtain ⟨l, tr, hrflag, hrpos⟩ := hrbase
      have htq : tq ≠ terminal := by
        intro ht
        subst tq
        have hki :=
          capBasePiece_eq_of_position_eq_same_terminal
            B d k i terminal hqpos
        subst k
        exact hqne hqflag
      have htr : tr ≠ terminal := by
        intro ht
        subst tr
        have hli :=
          capBasePiece_eq_of_position_eq_same_terminal
            B d l i terminal hrpos
        subst l
        exact hrne hrflag
      have hbool : tq = tr := by
        cases terminal <;> cases tq <;> cases tr <;>
          simp_all
      subst tr
      have hkl :=
        capBasePiece_eq_of_position_eq_same_terminal
          B d k l tq (hqpos.trans hrpos.symm)
      subst l
      exact hqflag.trans hrflag.symm
    · have hp0 :
          capBaseEndpointPosition B d i terminal = 0 :=
        (rawPoint_capLeftTerminal_eq_iff_position_eq_zero
          B f d i terminal).mp (hrleft ▸ hr)
      obtain ⟨hi0, ht0⟩ :=
        capBaseEndpointPosition_eq_zero B d i terminal hp0
      have hk0 :
          capBaseEndpointPosition B d k tq = 0 :=
        hqpos.trans hp0
      obtain ⟨hkzero, hqt0⟩ :=
        capBaseEndpointPosition_eq_zero B d k tq hk0
      have hflag :
          capBaseFlag B f d k tq =
            capBaseFlag B f d i terminal := by
        rw [hi0, ht0, hkzero, hqt0]
      exact False.elim (hqne (hqflag.trans hflag))
    · have hpend :
          capBaseEndpointPosition B d i terminal =
            RibbonBoundaryGeometry.faceStepLength B d :=
        (rawPoint_capRightTerminal_eq_iff_position_eq_end
          B f d i terminal).mp (hrright ▸ hr)
      have hqend :
          capBaseEndpointPosition B d k tq =
            RibbonBoundaryGeometry.faceStepLength B d :=
        hqpos.trans hpend
      have ht :=
        terminal_eq_true_of_capBaseEndpointPosition_eq_end
          B d i terminal hpend
      have hqt :=
        terminal_eq_true_of_capBaseEndpointPosition_eq_end
          B d k tq hqend
      subst terminal
      subst tq
      have hki :=
        capBasePiece_eq_of_position_eq_same_terminal
          B d k i true hqpos
      subst k
      exact False.elim (hqne hqflag)
  · have hp0 :
        capBaseEndpointPosition B d i terminal = 0 :=
      (rawPoint_capLeftTerminal_eq_iff_position_eq_zero
        B f d i terminal).mp (hqleft ▸ hq)
    obtain hrbase | hrleft | hrright :=
      endpointFlag_at_capBase B f d i terminal r hr
    · obtain ⟨l, tr, hrflag, hrpos⟩ := hrbase
      have hl0 :
          capBaseEndpointPosition B d l tr = 0 :=
        hrpos.trans hp0
      obtain ⟨hi0, ht0⟩ :=
        capBaseEndpointPosition_eq_zero B d i terminal hp0
      obtain ⟨hlzero, hrt0⟩ :=
        capBaseEndpointPosition_eq_zero B d l tr hl0
      have hflag :
          capBaseFlag B f d l tr =
            capBaseFlag B f d i terminal := by
        rw [hi0, ht0, hlzero, hrt0]
      exact False.elim (hrne (hrflag.trans hflag))
    · exact hqleft.trans hrleft.symm
    · have hpend :
          capBaseEndpointPosition B d i terminal =
            RibbonBoundaryGeometry.faceStepLength B d :=
        (rawPoint_capRightTerminal_eq_iff_position_eq_end
          B f d i terminal).mp (hrright ▸ hr)
      have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
      linarith
  · have hpend :
        capBaseEndpointPosition B d i terminal =
          RibbonBoundaryGeometry.faceStepLength B d :=
      (rawPoint_capRightTerminal_eq_iff_position_eq_end
        B f d i terminal).mp (hqright ▸ hq)
    obtain hrbase | hrleft | hrright :=
      endpointFlag_at_capBase B f d i terminal r hr
    · obtain ⟨l, tr, hrflag, hrpos⟩ := hrbase
      have hrend :
          capBaseEndpointPosition B d l tr =
            RibbonBoundaryGeometry.faceStepLength B d :=
        hrpos.trans hpend
      have ht :=
        terminal_eq_true_of_capBaseEndpointPosition_eq_end
          B d i terminal hpend
      have hrt :=
        terminal_eq_true_of_capBaseEndpointPosition_eq_end
          B d l tr hrend
      subst terminal
      subst tr
      have hli :=
        capBasePiece_eq_of_position_eq_same_terminal
          B d l i true hrpos
      subst l
      exact False.elim (hrne hrflag)
    · have hp0 :
          capBaseEndpointPosition B d i terminal = 0 :=
        (rawPoint_capLeftTerminal_eq_iff_position_eq_zero
          B f d i terminal).mp (hrleft ▸ hr)
      have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
      linarith
    · exact hqright.trans hrright.symm

/-- A radial endpoint flag cannot equal a base-piece endpoint flag. -/
theorem capLeftFlag_terminal_ne_capBaseFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    capLeftFlag B f d true ≠ capBaseFlag B f d i terminal := by
  intro h
  have hj := congrArg (fun p : EndpointFlag B => p.1) h
  by_cases hi : (i : Fin 6) = 0 <;>
    simp [capLeftFlag, capBaseFlag, capBaseIndex, hi] at hj

theorem capRightFlag_terminal_ne_capBaseFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    capRightFlag B f d true ≠ capBaseFlag B f d i terminal := by
  intro h
  have hj := congrArg (fun p : EndpointFlag B => p.1) h
  by_cases hi : (i : Fin 6) = 0 <;>
    simp [capRightFlag, capBaseFlag, capBaseIndex, hi] at hj

/-- Every cap-base endpoint has a second, distinct boundary flag. -/
theorem exists_endpointFlag_ne_at_capBase
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    ∃ q : EndpointFlag B,
      rawPoint B q =
          rawPoint B (capBaseFlag B f d i terminal) ∧
        q ≠ capBaseFlag B f d i terminal := by
  cases terminal
  · by_cases hi : i = capBaseZeroPiece B d
    · subst i
      refine ⟨capLeftFlag B f d true,
        rawPoint_capLeftTerminal_eq_baseZeroStart B f d, ?_⟩
      exact capLeftFlag_terminal_ne_capBaseFlag
        B f d (capBaseZeroPiece B d) false
    · obtain ⟨k, hk⟩ :=
        exists_capBasePredecessor B d i hi
      refine ⟨capBaseFlag B f d k true, ?_, ?_⟩
      · exact
          (rawPoint_capBaseFlag_eq_iff_position_eq
            B f d k i true false).mpr hk
      · intro h
        have ht := congrArg
          (fun p : EndpointFlag B => p.2.2) h
        change true = false at ht
        exact Bool.noConfusion ht
  · rcases exists_capBaseSuccessor_or_end B d i with
      hsucc | hend
    · obtain ⟨k, hk⟩ := hsucc
      refine ⟨capBaseFlag B f d k false, ?_, ?_⟩
      · exact
          (rawPoint_capBaseFlag_eq_iff_position_eq
            B f d k i false true).mpr hk
      · intro h
        have ht := congrArg
          (fun p : EndpointFlag B => p.2.2) h
        change false = true at ht
        exact Bool.noConfusion ht
    · refine ⟨capRightFlag B f d true,
        rawPoint_capRightTerminal_eq_of_position_eq_end
          B f d i true hend, ?_⟩
      exact capRightFlag_terminal_ne_capBaseFlag B f d i true

/-- Every active cap-base corner has exactly two endpoint rays. -/
theorem card_sectorRay_incident_capBaseFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : CapBasePiece B d)
    (terminal : Bool) :
    Fintype.card
        (PolygonalEndpointLink.SectorRay B
          (incidentOfFlag B (capBaseFlag B f d i terminal))) = 2 := by
  let p := capBaseFlag B f d i terminal
  let x :
      PolygonalEndpointLink.SectorRay B
        (incidentOfFlag B p) :=
    ⟨p, rfl⟩
  rw [← Nat.card_eq_fintype_card]
  apply (Nat.card_eq_two_iff' x).mpr
  obtain ⟨q, hq, hqne⟩ :=
    exists_endpointFlag_ne_at_capBase B f d i terminal
  let y :
      PolygonalEndpointLink.SectorRay B
        (incidentOfFlag B p) :=
    ⟨q, hq⟩
  refine ⟨y, ?_, ?_⟩
  · intro hy
    apply hqne
    exact congrArg Subtype.val hy
  · intro z hz
    apply Subtype.ext
    have hzflag : z.1 ≠ p := by
      intro hzp
      apply hz
      exact Subtype.ext hzp
    exact endpointFlag_eq_of_rawPoint_eq_capBase_of_ne
      B f d i terminal z.1 q z.property hq hzflag hqne

/-- The two endpoint rays at the left base vertex, bundled explicitly. -/
noncomputable def capLeftBaseRay
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (side : Bool) :
    PolygonalEndpointLink.SectorRay B
      (incidentOfFlag B
        (capBaseFlag B f d (capBaseZeroPiece B d) false)) :=
  if side then
    ⟨capLeftFlag B f d true,
      rawPoint_capLeftTerminal_eq_baseZeroStart B f d⟩
  else
    ⟨capBaseFlag B f d (capBaseZeroPiece B d) false, rfl⟩

theorem capLeftFlag_terminal_ne_baseZeroFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    capLeftFlag B f d true ≠
      capBaseFlag B f d (capBaseZeroPiece B d) false := by
  intro h
  have hj := congrArg (fun p : EndpointFlag B => p.1) h
  simp [capLeftFlag, capBaseFlag, capBaseZeroPiece,
    capBaseIndex] at hj

/-- The rays at the left base vertex are equivalent to `Bool`. -/
noncomputable def capLeftBaseRayEquivBool
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    PolygonalEndpointLink.SectorRay B
        (incidentOfFlag B
          (capBaseFlag B f d (capBaseZeroPiece B d) false)) ≃ Bool := by
  classical
  let p :=
    capBaseFlag B f d (capBaseZeroPiece B d) false
  refine
    { toFun := fun r => if r.1 = p then false else true
      invFun := capLeftBaseRay B f d
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    obtain hbase | hleft | hright :=
      endpointFlag_at_capBase B f d
        (capBaseZeroPiece B d) false r.1 r.property
    · obtain ⟨k, terminal, hr, hpos⟩ := hbase
      have hzero :
          capBaseEndpointPosition B d k terminal = 0 := by
        simpa [capBaseEndpointPosition, capBaseZeroPiece,
          segmentOffset] using hpos
      obtain ⟨rfl, rfl⟩ :=
        capBaseEndpointPosition_eq_zero B d k terminal hzero
      have hh : r = ⟨p, rfl⟩ := Subtype.ext hr
      subst r
      simp [p, capLeftBaseRay]
    · have hh :
          r = ⟨capLeftFlag B f d true,
            rawPoint_capLeftTerminal_eq_baseZeroStart B f d⟩ :=
        Subtype.ext hleft
      subst r
      simp [p, capLeftBaseRay,
        capLeftFlag_terminal_ne_baseZeroFlag B f d]
    · exact False.elim
        (capRightTerminal_ne_baseZeroStart B f d
          (hright ▸ r.property))
  · intro side
    cases side
    · simp [p, capLeftBaseRay]
    · simp [p, capLeftBaseRay,
        capLeftFlag_terminal_ne_baseZeroFlag B f d]

theorem card_sectorRay_incident_capLeftBase
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Fintype.card
        (PolygonalEndpointLink.SectorRay B
          (incidentOfFlag B
            (capBaseFlag B f d
              (capBaseZeroPiece B d) false))) = 2 := by
  rw [Fintype.card_congr (capLeftBaseRayEquivBool B f d)]
  decide

private theorem card_sectorRay_of_representative
    (B : RibbonBlueprint G)
    {u : EndpointVertex B}
    (x : PolygonalEndpointLink.Sector B u)
    (p : EndpointFlag B)
    (hp : rawPoint B p = x.1)
    (hcard :
      Fintype.card
          (PolygonalEndpointLink.SectorRay B
            (incidentOfFlag B p)) = 2) :
    Fintype.card (PolygonalEndpointLink.SectorRay B x) = 2 := by
  have hu :
      u = Quotient.mk (endpointSetoid B) p := by
    apply injective_vertexPoint B
    calc
      vertexPoint B u = quotientMap B x.1 := x.property.2.symm
      _ = quotientMap B (rawPoint B p) :=
        congrArg (quotientMap B) hp.symm
      _ = vertexPoint B
          (Quotient.mk (endpointSetoid B) p) := rfl
  subst u
  have hx : x = incidentOfFlag B p := by
    apply Subtype.ext
    exact hp.symm
  subst x
  exact hcard

/-- Every incident raw endpoint in a cap triangle has exactly two rays. -/
theorem card_sectorRay_of_eq_rawCapTriangle
    (B : RibbonBlueprint G)
    {u : EndpointVertex B}
    (x : PolygonalEndpointLink.Sector B u)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (z : CapMetricGluing.FaceTriangle B f d)
    (hx : x.1 = rawCapTriangle B f d z) :
    Fintype.card (PolygonalEndpointLink.SectorRay B x) = 2 := by
  have hend : x.1 ∈ Set.range (rawPoint B) := by
    simpa only [range_rawPoint B] using x.property.1
  obtain ⟨q, hq⟩ := hend
  have hcap : rawPoint B q = rawCapTriangle B f d z :=
    hq.trans hx
  rcases q with ⟨j, right, terminal⟩
  rcases j with e | j
  · have hk := congrArg (rawCellKind B) hcap
    cases right <;>
      norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
        glueRight, rawSquare, rawBand, rawCapTriangle] at hk <;>
      omega
  · rcases j with j | j
    · rcases j with ⟨f', e⟩
      cases right
      · have hk := congrArg (rawCellKind B) hcap
        norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
          rawBand, rawCapTriangle] at hk
        omega
      · have hf := congrArg (rawCapFace B) hcap
        have he := congrArg (rawCapDart B) hcap
        simp [rawCapFace, rawCapDart, rawCapTriangle,
          rawPoint, glueSide, glueRight] at hf he
        subst f'
        have hed : e = d := Subtype.ext he
        subst e
        apply card_sectorRay_of_representative B x
          (capBaseFlag B f d (capBaseZeroPiece B d) terminal)
        · simpa [capBaseFlag, capBaseIndex,
            capBaseZeroPiece] using hq
        · exact card_sectorRay_incident_capBaseFlag
            B f d (capBaseZeroPiece B d) terminal
    · rcases j with j | j
      · rcases j with ⟨f', e, l⟩
        cases right
        · have hk := congrArg (rawCellKind B) hcap
          norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
            rawSquare, rawCapTriangle] at hk
          omega
        · have hf := congrArg (rawCapFace B) hcap
          have he := congrArg (rawCapDart B) hcap
          simp [rawCapFace, rawCapDart, rawCapTriangle,
            rawPoint, glueSide, glueRight] at hf he
          subst f'
          have hed : e = d := Subtype.ext he
          subst e
          let k : CapBasePiece B d := ⟨l, l.property.2⟩
          apply card_sectorRay_of_representative B x
            (capBaseFlag B f d k terminal)
          · have hl : (l : Fin 6) ≠ 0 := l.property.1
            simpa [k, capBaseFlag, capBaseIndex, hl] using hq
          · exact card_sectorRay_incident_capBaseFlag
              B f d k terminal
      · rcases j with j | j
        · rcases j with ⟨f', e⟩
          cases right
          · have hf := congrArg (rawCapFace B) hcap
            have he := congrArg (rawCapDart B) hcap
            simp [rawCapFace, rawCapDart, rawCapTriangle,
              rawPoint, glueSide, glueLeft] at hf he
            subst f'
            have hed : e = d := Subtype.ext he
            subst e
            cases terminal
            · apply card_sectorRay_of_representative B x
                (capRightFlag B f d false)
              · simpa [capRightFlag] using hq
              · exact card_sectorRay_incident_capApex B f d
            · obtain ⟨k, hk⟩ := exists_capBasePiece_at_end B d
              apply card_sectorRay_of_representative B x
                (capBaseFlag B f d k true)
              · exact
                  (rawPoint_capRightTerminal_eq_of_position_eq_end
                    B f d k true hk).symm.trans
                    (by simpa [capRightFlag] using hq)
              · exact card_sectorRay_incident_capBaseFlag
                  B f d k true
          · have hf := congrArg (rawCapFace B) hcap
            have he := congrArg (rawCapDart B) hcap
            simp [rawCapFace, rawCapDart, rawCapTriangle,
              rawPoint, glueSide, glueRight] at hf he
            subst f'
            have hed :
                CapCombinatorics.successor
                    B.rotationSystem f e = d :=
              Subtype.ext he
            have epred :
                e =
                  (CapCombinatorics.successor
                    B.rotationSystem f).symm d := by
              rw [← hed]
              exact
                ((CapCombinatorics.successor
                  B.rotationSystem f).symm_apply_apply e).symm
            subst e
            cases terminal
            · apply card_sectorRay_of_representative B x
                (capRightFlag B f d false)
              · exact
                  (rawPoint_capLeftFlag_apex B f d).symm.trans
                    (by simpa [capLeftFlag] using hq)
              · exact card_sectorRay_incident_capApex B f d
            · apply card_sectorRay_of_representative B x
                (capBaseFlag B f d (capBaseZeroPiece B d) false)
              · exact
                  (rawPoint_capLeftTerminal_eq_baseZeroStart
                    B f d).symm.trans
                    (by simpa [capLeftFlag] using hq)
              · exact card_sectorRay_incident_capLeftBase B f d
        · rcases j with ⟨v, l⟩
          have hk := congrArg (rawCellKind B) hcap
          cases right <;>
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              glueRight, rawSquare, rawIsolatedCap,
              rawCapTriangle] at hk <;>
            omega

end PolygonalEndpointCapRays
end SdpBounds
