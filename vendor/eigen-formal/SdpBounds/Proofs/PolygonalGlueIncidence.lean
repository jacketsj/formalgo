import SdpBounds.Proofs.PolygonalGlueClosed

/-!
# Incidence of open polygonal sides

This file proves the local coordinate facts used to shorten gluing chains.
The strict interiors of the sides of a polygonal cell are disjoint; all
possible branching of the gluing relation therefore occurs at the finite
set `glueEndpointSet`.
-/

namespace SdpBounds
namespace PolygonalGlueIncidence

open PolygonalSurfaceQuotient
open PolygonalGlueClosed
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

private theorem unitParam_ne_zero
    {t : Set.Icc (0 : ℝ) 1} (ht : 0 < (t : ℝ)) :
    t ≠ 0 := by
  intro h
  have hc := congrArg Subtype.val h
  change (t : ℝ) = 0 at hc
  linarith

private theorem unitParam_ne_one
    {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) < 1) :
    t ≠ 1 := by
  intro h
  have hc := congrArg Subtype.val h
  change (t : ℝ) = 1 at hc
  linarith

private theorem heq_subtype_of_coe_eq
    {s : Set ℝ} {t u : s} (h : (t : ℝ) = (u : ℝ)) :
    HEq t u := by
  have htu : t = u := Subtype.ext h
  cases htu
  rfl

private theorem segmentLength_le_one
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6) :
    segmentLength B d i ≤ 1 := by
  have hin0 := RibbonBoundaryGeometry.incomingStart_nonneg B d
  have hin1 := RibbonBoundaryGeometry.incomingStart_le_one B d
  have hs0 := RibbonBoundaryGeometry.successorEnd_nonneg B d
  have hs1 := RibbonBoundaryGeometry.successorEnd_le_one B d
  by_cases hw :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d <;>
    fin_cases i <;>
    simp [segmentLength, hw, Fin.ext_iff] <;> linarith

theorem squareSide_eq_of_interior
    {i k : Fin 4} {t u : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1)
    (h : squareSide i t = squareSide k u) :
    i = k ∧ t = u := by
  fin_cases i <;> fin_cases k <;>
    simp [squareSide, squareSidePoint, Fin.ext_iff] at h ⊢
  all_goals
    rcases ht with ⟨ht0, ht1⟩
    rcases hu with ⟨hu0, hu1⟩
    first
    | exact Subtype.ext h
    | exfalso; linarith

theorem oppositeSquareSide_eq_of_interior
    {i k : Fin 4} {t u : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1)
    (h : oppositeSquareSide i t = oppositeSquareSide k u) :
    i = k ∧ t = u := by
  fin_cases i <;> fin_cases k <;>
    simp [oppositeSquareSide, squareSide, squareSidePoint,
      Fin.ext_iff] at h ⊢
  all_goals
    rcases ht with ⟨ht0, ht1⟩
    rcases hu with ⟨hu0, hu1⟩
    first
    | exact Subtype.ext h
    | exfalso; linarith

theorem squareSide_interior_ne_endpoint
    {i k : Fin 4} {t : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (terminal : Bool) :
    squareSide i t ≠
      squareSide k
      (if terminal then
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
        else ⟨0, by norm_num⟩) := by
  intro h
  rcases ht with ⟨ht0, ht1⟩
  cases terminal
  · fin_cases i <;> fin_cases k <;>
      simp [squareSide, squareSidePoint, Fin.ext_iff] at h
    all_goals
      try simp only [Subtype.ext_iff] at h
      norm_num at h
      first
      | exact unitParam_ne_zero ht0 h
      | exact unitParam_ne_one ht1 h
      | linarith
  · fin_cases i <;> fin_cases k <;>
      simp [squareSide, squareSidePoint, Fin.ext_iff] at h
    all_goals
      try simp only [Subtype.ext_iff] at h
      norm_num at h
      first
      | exact unitParam_ne_zero ht0 h
      | exact unitParam_ne_one ht1 h
      | linarith

theorem oppositeSquareSide_interior_ne_endpoint
    {i k : Fin 4} {t : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (terminal : Bool) :
    oppositeSquareSide i t ≠
      oppositeSquareSide k
        (if terminal then
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
        else ⟨0, by norm_num⟩) := by
  intro h
  rcases ht with ⟨ht0, ht1⟩
  cases terminal
  · fin_cases i <;> fin_cases k <;>
      simp [oppositeSquareSide, squareSide, squareSidePoint,
        Fin.ext_iff] at h
    all_goals
      try simp only [Subtype.ext_iff] at h
      norm_num at h
      first
      | exact unitParam_ne_zero ht0 h
      | exact unitParam_ne_one ht1 h
      | linarith
  · fin_cases i <;> fin_cases k <;>
      simp [oppositeSquareSide, squareSide, squareSidePoint,
        Fin.ext_iff] at h
    all_goals
      try simp only [Subtype.ext_iff] at h
      norm_num at h
      first
      | exact unitParam_ne_zero ht0 h
      | exact unitParam_ne_one ht1 h
      | linarith

/-! ## Edge-band sides -/

theorem partner_eq_of_rawBandAttach_eq
    (B : RibbonBlueprint G)
    {d k : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    {u : RibbonBandGluing.AttachmentParam B k}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < B.dartWidth k)
    (h :
      rawBand B d.1 (RibbonBandGluing.bandAttach B d t) =
        rawBand B k.1 (RibbonBandGluing.bandAttach B k u)) :
    rawSquare B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d t) =
      rawSquare B (G.dartVertex k)
        (RibbonBandGluing.squareAttach B k u) := by
  rcases d with ⟨e, b⟩
  rcases k with ⟨e', b'⟩
  rcases ht with ⟨ht0, ht1⟩
  rcases hu with ⟨hu0, hu1⟩
  cases b
  · cases b'
    · simp [rawBand, RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hy := congrArg Prod.snd hp'
      change (t : ℝ) = (u : ℝ) at hy
      have htu : t = u := Subtype.ext hy
      cases htu
      rfl
    · simp [rawBand, RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hx := congrArg Prod.fst hp'
      exact False.elim (zero_ne_one hx)
  · cases b'
    · simp [rawBand, RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hx := congrArg Prod.fst hp'
      exact False.elim (one_ne_zero hx)
    · simp [rawBand, RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hy := congrArg Prod.snd hp'
      change B.dartWidth (e, true) - (t : ℝ) =
        B.dartWidth (e, true) - (u : ℝ) at hy
      have htu : t = u := Subtype.ext (by linarith)
      cases htu
      rfl

theorem rawBandAttach_ne_rawBandLongBoundary
    (B : RibbonBlueprint G)
    {d : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    {f : B.rotationSystem.Face}
    {k : FaceDart B.rotationSystem f}
    {u : SegmentParam B k 0}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1) :
    rawBand B d.1 (RibbonBandGluing.bandAttach B d t) ≠
      rawBand B (k : G.Dart).1 (bandLongBoundary B k u) := by
  intro h
  rcases d with ⟨e, b⟩
  rcases k with ⟨⟨e', b'⟩, hk⟩
  cases b <;> cases b' <;>
    simp [rawBand, RibbonBandGluing.bandAttach,
      RibbonBandGluing.bandPoint, bandLongBoundary,
      bandLongBoundaryPoint] at h
  all_goals
    rcases ht with ⟨ht0, ht1⟩
    rcases hu with ⟨hu0, hu1⟩
  all_goals
    rcases h with ⟨rfl, hp⟩
    have hp' := congrArg Subtype.val (eq_of_heq hp)
    have hx := congrArg Prod.fst hp'
    norm_num [RibbonBlueprint.dartWidth] at hx
    linarith

theorem partner_eq_of_rawBandLongBoundary_eq
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {t : SegmentParam B d 0}
    {u : SegmentParam B k 0}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1)
    (h :
      rawBand B (d : G.Dart).1 (bandLongBoundary B d t) =
        rawBand B (k : G.Dart).1 (bandLongBoundary B k u)) :
    rawCapTriangle B f d (capBaseSegment B f d 0 t) =
      rawCapTriangle B f' k (capBaseSegment B f' k 0 u) := by
  rcases d with ⟨⟨e, b⟩, hd⟩
  rcases k with ⟨⟨e', b'⟩, hk⟩
  rcases ht with ⟨ht0, ht1⟩
  rcases hu with ⟨hu0, hu1⟩
  cases b
  · cases b'
    · simp [rawBand, bandLongBoundary,
        bandLongBoundaryPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hx := congrArg Prod.fst hp'
      norm_num at hx
      have hff : f = f' := hd.symm.trans hk
      cases hff
      have hproof : hd = hk := Subsingleton.elim _ _
      cases hproof
      have htu : t = u := Subtype.ext hx
      cases htu
      rfl
    · simp [rawBand, bandLongBoundary,
        bandLongBoundaryPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hy := congrArg Prod.snd hp'
      norm_num at hy
      linarith [B.width_pos e]
  · cases b'
    · simp [rawBand, bandLongBoundary,
        bandLongBoundaryPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hy := congrArg Prod.snd hp'
      norm_num at hy
      linarith [B.width_pos e]
    · simp [rawBand, bandLongBoundary,
        bandLongBoundaryPoint] at h
      rcases h with ⟨rfl, hp⟩
      have hp' := congrArg Subtype.val (eq_of_heq hp)
      have hx := congrArg Prod.fst hp'
      norm_num at hx
      have hff : f = f' := hd.symm.trans hk
      cases hff
      have hproof : hd = hk := Subsingleton.elim _ _
      cases hproof
      have htu : t = u := Subtype.ext (by linarith)
      cases htu
      rfl

/-! ## Subdivision of a cap-triangle base -/

private theorem segmentOffset_add_param_injective
    (B : RibbonBlueprint G) (d : G.Dart)
    {i k : Fin 6}
    {t : SegmentParam B d i} {u : SegmentParam B d k}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B d k)
    (h : segmentOffset B d i + (t : ℝ) =
      segmentOffset B d k + (u : ℝ)) :
    i = k ∧ (t : ℝ) = (u : ℝ) := by
  have hin0 := RibbonBoundaryGeometry.incomingStart_nonneg B d
  have hin1 := RibbonBoundaryGeometry.incomingStart_le_one B d
  have hs0 := RibbonBoundaryGeometry.successorEnd_nonneg B d
  have hs1 := RibbonBoundaryGeometry.successorEnd_le_one B d
  by_cases hw :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d
  all_goals
    fin_cases i <;> fin_cases k <;>
      simp [segmentOffset, segmentLength, hw, Fin.ext_iff] at h ⊢
  all_goals
    rcases ht with ⟨ht0, ht1⟩
    rcases hu with ⟨hu0, hu1⟩
    have htone : (t : ℝ) < 1 :=
      lt_of_lt_of_le ht1 (segmentLength_le_one B d _)
    have huone : (u : ℝ) < 1 :=
      lt_of_lt_of_le hu1 (segmentLength_le_one B d _)
    simp [segmentLength, hw, Fin.ext_iff] at ht1 hu1
  all_goals
    first
    | exact h
    | exfalso; linarith

private theorem capBaseSegment_parameter_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {i k : Fin 6}
    {t : SegmentParam B d i} {u : SegmentParam B d k}
    (h : capBaseSegment B f d i t =
      capBaseSegment B f d k u) :
    segmentOffset B d i + (t : ℝ) =
      segmentOffset B d k + (u : ℝ) := by
  have hcoord := congrArg
    (fun p : CapMetricGluing.FaceTriangle B f d => p.1 0) h
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  simp only [capBaseSegment, AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, Fin.isValue,
    smul_eq_mul] at hcoord
  field_simp [ne_of_gt hs] at hcoord
  linarith

private def rawCapFace
    (B : RibbonBlueprint G) :
    RawCell B → Option B.rotationSystem.Face
  | Sum.inr (Sum.inr (Sum.inl p)) => some p.1
  | _ => none

private def rawCapDart
    (B : RibbonBlueprint G) :
    RawCell B → Option G.Dart
  | Sum.inr (Sum.inr (Sum.inl p)) => some p.2.1
  | _ => none

private noncomputable def rawCapCoordZero
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inr (Sum.inr (Sum.inl p)) => p.2.2.1 0
  | _ => 0

private noncomputable def rawCapCoordOne
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inr (Sum.inr (Sum.inl p)) => p.2.2.1 1
  | _ => 0

private theorem rawCapPoint_eq_of_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {p q : CapMetricGluing.FaceTriangle B f d}
    (h : rawCapTriangle B f d p = rawCapTriangle B f d q) :
    p = q := by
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

theorem partner_eq_of_rawCapBase_eq
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {i l : Fin 6}
    {t : SegmentParam B d i} {u : SegmentParam B k l}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k l)
    (h : rawCapTriangle B f d (capBaseSegment B f d i t) =
      rawCapTriangle B f' k (capBaseSegment B f' k l u)) :
    f = f' ∧ HEq d k ∧ i = l ∧ HEq t u := by
  have hff' := congrArg (rawCapFace B) h
  have hdk' := congrArg (rawCapDart B) h
  have hcoord := congrArg (rawCapCoordZero B) h
  simp only [rawCapFace, rawCapDart, rawCapCoordZero,
    rawCapTriangle, Option.some.injEq] at hff' hdk' hcoord
  have hff : f = f' := hff'
  subst f'
  have hdk : d = k := Subtype.ext hdk'
  clear h
  subst k
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  simp only [capBaseSegment, AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, Fin.isValue,
    smul_eq_mul] at hcoord
  field_simp [ne_of_gt hs] at hcoord
  have hoff :
      segmentOffset B d i + (t : ℝ) =
        segmentOffset B d l + (u : ℝ) := by
    linarith
  rcases segmentOffset_add_param_injective B d ht hu hoff with
    ⟨hil, htu⟩
  subst l
  have htueq : t = u := Subtype.ext htu
  exact ⟨rfl, HEq.rfl, rfl, htueq ▸ HEq.rfl⟩

/-- Two open zeroth cap-base occurrences have equal band partners. -/
theorem partner_eq_of_rawCapBaseZero_eq
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {t : SegmentParam B d 0} {u : SegmentParam B k 0}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d 0)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k 0)
    (h : rawCapTriangle B f d (capBaseSegment B f d 0 t) =
      rawCapTriangle B f' k (capBaseSegment B f' k 0 u)) :
    rawBand B (d : G.Dart).1 (bandLongBoundary B d t) =
      rawBand B (k : G.Dart).1 (bandLongBoundary B k u) := by
  rcases partner_eq_of_rawCapBase_eq B ht hu h with
    ⟨rfl, hdk, _hil, htu⟩
  have hdk' : d = k := eq_of_heq hdk
  subst k
  have htu' : t = u := eq_of_heq htu
  subst u
  rfl

/-- Two open positive cap-base occurrences have equal square partners. -/
theorem partner_eq_of_rawCapBasePositive_eq
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {i : PositiveSquareSegment B f d}
    {l : PositiveSquareSegment B f' k}
    {t : SegmentParam B d i} {u : SegmentParam B k l}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k l)
    (h : rawCapTriangle B f d (capBaseSegment B f d i t) =
      rawCapTriangle B f' k (capBaseSegment B f' k l u)) :
    rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d i t) =
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem k))
        (squareBoundary B k l u) := by
  rcases partner_eq_of_rawCapBase_eq B ht hu h with
    ⟨rfl, hdk, hil, htu⟩
  have hdk' : d = k := eq_of_heq hdk
  subst k
  have hil' : i = l := Subtype.ext hil
  subst l
  have htu' : t = u := eq_of_heq htu
  subst u
  rfl

/-- A zeroth open cap-base occurrence cannot equal a positive one. -/
theorem rawCapBaseZero_ne_rawCapBasePositive
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {i : PositiveSquareSegment B f' k}
    {t : SegmentParam B d 0} {u : SegmentParam B k i}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d 0)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k i) :
    rawCapTriangle B f d (capBaseSegment B f d 0 t) ≠
      rawCapTriangle B f' k (capBaseSegment B f' k i u) := by
  intro h
  have hi := (partner_eq_of_rawCapBase_eq B ht hu h).2.2.1
  exact i.property.1 hi.symm

/-! ## Radial legs of cap triangles -/

private theorem capBaseSegment_ne_faceRightLeg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {i : Fin 6} {t : SegmentParam B d i}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    (hu : 0 < (u : ℝ) ∧
      (u : ℝ) < RibbonBoundaryGeometry.capRadius B f) :
    capBaseSegment B f d i t ≠
      CapMetricGluing.faceRightLeg B f d u := by
  intro h
  rcases hu with ⟨hu0, huR⟩
  have hy := congrArg
    (fun p : CapMetricGluing.FaceTriangle B f d => p.1 1) h
  let R := RibbonBoundaryGeometry.capRadius B f
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height R s
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  have htri :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  simp only [capBaseSegment, CapMetricGluing.faceRightLeg,
    CapMetricGluing.rightLeg, AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_one,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase,
    IsoscelesCapTriangle.apex, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    Fin.isValue, smul_eq_mul] at hy
  dsimp [R, H, s] at hy hH
  field_simp [ne_of_gt hR] at hy
  ring_nf at hy
  have hp :
      0 <
        RibbonBoundaryGeometry.faceStepLength B d *
          IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
          (RibbonBoundaryGeometry.capRadius B f - (u : ℝ)) :=
    mul_pos (mul_pos hs hH) (sub_pos.mpr huR)
  nlinarith [hp]

private theorem capBaseSegment_ne_faceLeftLeg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {i : Fin 6} {t : SegmentParam B d i}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    (hu : 0 < (u : ℝ) ∧
      (u : ℝ) < RibbonBoundaryGeometry.capRadius B f) :
    capBaseSegment B f d i t ≠
      CapMetricGluing.faceLeftLeg B f d u := by
  intro h
  rcases hu with ⟨hu0, huR⟩
  have hy := congrArg
    (fun p : CapMetricGluing.FaceTriangle B f d => p.1 1) h
  let R := RibbonBoundaryGeometry.capRadius B f
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height R s
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  have htri :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  simp only [capBaseSegment, CapMetricGluing.faceLeftLeg,
    CapMetricGluing.leftLeg, AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_one,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase,
    IsoscelesCapTriangle.apex, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    Fin.isValue, smul_eq_mul] at hy
  dsimp [R, H, s] at hy hH
  field_simp [ne_of_gt hR] at hy
  ring_nf at hy
  have hp :
      0 <
        RibbonBoundaryGeometry.faceStepLength B d *
          IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
          (RibbonBoundaryGeometry.capRadius B f - (u : ℝ)) :=
    mul_pos (mul_pos hs hH) (sub_pos.mpr huR)
  nlinarith [hp]

private theorem faceRightLeg_ne_faceLeftLeg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {t u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    (ht : 0 < (t : ℝ))
    (hu : 0 < (u : ℝ)) :
    CapMetricGluing.faceRightLeg B f d t ≠
      CapMetricGluing.faceLeftLeg B f d u := by
  intro h
  have hx := congrArg
    (fun p : CapMetricGluing.FaceTriangle B f d => p.1 0) h
  let R := RibbonBoundaryGeometry.capRadius B f
  let s := RibbonBoundaryGeometry.faceStepLength B d
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  simp only [CapMetricGluing.faceRightLeg,
    CapMetricGluing.faceLeftLeg,
    CapMetricGluing.rightLeg, CapMetricGluing.leftLeg,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase,
    IsoscelesCapTriangle.apex, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    Fin.isValue, smul_eq_mul] at hx
  try dsimp [R, s] at hx
  field_simp [ne_of_gt hR] at hx
  ring_nf at hx
  nlinarith

theorem partner_eq_of_rawFaceRightLeg_eq
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f')}
    (h : rawCapTriangle B f d
          (CapMetricGluing.faceRightLeg B f d t) =
        rawCapTriangle B f' k
          (CapMetricGluing.faceRightLeg B f' k u)) :
    rawCapTriangle B f
          (CapCombinatorics.successor B.rotationSystem f d)
          (CapMetricGluing.faceLeftLeg B f
            (CapCombinatorics.successor B.rotationSystem f d) t) =
      rawCapTriangle B f'
          (CapCombinatorics.successor B.rotationSystem f' k)
          (CapMetricGluing.faceLeftLeg B f'
            (CapCombinatorics.successor B.rotationSystem f' k) u) := by
  have hff := congrArg (rawCapFace B) h
  have hdk := congrArg (rawCapDart B) h
  have hx := congrArg (rawCapCoordZero B) h
  simp only [rawCapFace, rawCapDart, rawCapCoordZero,
    rawCapTriangle, Option.some.injEq] at hff hdk hx
  subst f'
  have hdk' : d = k := Subtype.ext hdk
  subst k
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  simp only [CapMetricGluing.faceRightLeg,
    CapMetricGluing.rightLeg,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.rightBase,
    IsoscelesCapTriangle.apex, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    Fin.isValue, smul_eq_mul] at hx
  field_simp [ne_of_gt hR] at hx
  have htu : t = u := Subtype.ext (by nlinarith)
  subst u
  rfl

theorem partner_eq_of_rawSuccessorLeftLeg_eq
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f')}
    (h :
      rawCapTriangle B f
          (CapCombinatorics.successor B.rotationSystem f d)
          (CapMetricGluing.faceLeftLeg B f
            (CapCombinatorics.successor B.rotationSystem f d) t) =
        rawCapTriangle B f'
          (CapCombinatorics.successor B.rotationSystem f' k)
          (CapMetricGluing.faceLeftLeg B f'
            (CapCombinatorics.successor B.rotationSystem f' k) u)) :
    rawCapTriangle B f d
          (CapMetricGluing.faceRightLeg B f d t) =
      rawCapTriangle B f' k
          (CapMetricGluing.faceRightLeg B f' k u) := by
  have hff := congrArg (rawCapFace B) h
  have hdk := congrArg (rawCapDart B) h
  have hx := congrArg (rawCapCoordZero B) h
  simp only [rawCapFace, rawCapDart, rawCapCoordZero,
    rawCapTriangle, Option.some.injEq] at hff hdk hx
  subst f'
  have hsucc :
      CapCombinatorics.successor B.rotationSystem f d =
        CapCombinatorics.successor B.rotationSystem f k :=
    Subtype.ext hdk
  have hdk' : d = k :=
    (CapCombinatorics.successor B.rotationSystem f).injective hsucc
  subst k
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B
    (CapCombinatorics.successor B.rotationSystem f d)
  simp only [CapMetricGluing.faceLeftLeg,
    CapMetricGluing.leftLeg,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.apex, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    Fin.isValue, smul_eq_mul] at hx
  field_simp [ne_of_gt hR] at hx
  have htu : t = u := Subtype.ext (by nlinarith)
  subst u
  rfl

theorem rawCapBase_ne_rawFaceRightLeg
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {i : Fin 6} {t : SegmentParam B d i}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f')}
    (hu : 0 < (u : ℝ) ∧
      (u : ℝ) < RibbonBoundaryGeometry.capRadius B f') :
    rawCapTriangle B f d (capBaseSegment B f d i t) ≠
      rawCapTriangle B f' k
        (CapMetricGluing.faceRightLeg B f' k u) := by
  intro h
  have hff := congrArg (rawCapFace B) h
  have hdk := congrArg (rawCapDart B) h
  simp only [rawCapFace, rawCapDart, rawCapTriangle,
    Option.some.injEq] at hff hdk
  subst f'
  have hdk' : d = k := Subtype.ext hdk
  subst k
  apply capBaseSegment_ne_faceRightLeg B f d hu
  exact rawCapPoint_eq_of_eq B f d h

theorem rawCapBase_ne_rawFaceLeftLeg
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {i : Fin 6} {t : SegmentParam B d i}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f')}
    (hu : 0 < (u : ℝ) ∧
      (u : ℝ) < RibbonBoundaryGeometry.capRadius B f') :
    rawCapTriangle B f d (capBaseSegment B f d i t) ≠
      rawCapTriangle B f' k
        (CapMetricGluing.faceLeftLeg B f' k u) := by
  intro h
  have hff := congrArg (rawCapFace B) h
  have hdk := congrArg (rawCapDart B) h
  simp only [rawCapFace, rawCapDart, rawCapTriangle,
    Option.some.injEq] at hff hdk
  subst f'
  have hdk' : d = k := Subtype.ext hdk
  subst k
  apply capBaseSegment_ne_faceLeftLeg B f d hu
  exact rawCapPoint_eq_of_eq B f d h

theorem rawFaceRightLeg_ne_rawFaceLeftLeg
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f')}
    (ht : 0 < (t : ℝ)) (hu : 0 < (u : ℝ)) :
    rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d t) ≠
      rawCapTriangle B f' k
        (CapMetricGluing.faceLeftLeg B f' k u) := by
  intro h
  have hff := congrArg (rawCapFace B) h
  have hdk := congrArg (rawCapDart B) h
  simp only [rawCapFace, rawCapDart, rawCapTriangle,
    Option.some.injEq] at hff hdk
  subst f'
  have hdk' : d = k := Subtype.ext hdk
  subst k
  apply faceRightLeg_ne_faceLeftLeg B f d ht hu
  exact rawCapPoint_eq_of_eq B f d h

theorem rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    {u : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f')}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < RibbonBoundaryGeometry.capRadius B f)
    (hu : 0 < (u : ℝ) ∧
      (u : ℝ) < RibbonBoundaryGeometry.capRadius B f') :
    rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d t) ≠
      rawCapTriangle B f' k
        (CapMetricGluing.faceLeftLeg B f' k u) :=
  rawFaceRightLeg_ne_rawFaceLeftLeg B ht.1 hu.1

/-! ## Vertex-square attachment intervals -/

private def rawSquareVertex
    (B : RibbonBlueprint G) :
    RawCell B → Option G.Vertex
  | Sum.inl p => some p.1
  | _ => none

private noncomputable def rawSquareCoordX
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inl p => p.2.1.1
  | _ => 0

private noncomputable def rawSquareCoordY
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inl p => p.2.1.2
  | _ => 0

theorem partner_eq_of_rawSquareAttach_eq
    (B : RibbonBlueprint G)
    {d k : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    {u : RibbonBandGluing.AttachmentParam B k}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < B.dartWidth k)
    (h :
      rawSquare B (G.dartVertex d)
          (RibbonBandGluing.squareAttach B d t) =
        rawSquare B (G.dartVertex k)
          (RibbonBandGluing.squareAttach B k u)) :
    rawBand B d.1 (RibbonBandGluing.bandAttach B d t) =
      rawBand B k.1 (RibbonBandGluing.bandAttach B k u) := by
  have hv := congrArg (rawSquareVertex B) h
  have hx := congrArg (rawSquareCoordX B) h
  simp only [rawSquareVertex, rawSquareCoordX, rawSquare,
    RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
    Option.some.injEq] at hv hx
  by_cases hdk : d = k
  · subst k
    have htu : t = u := Subtype.ext (by linarith)
    subst u
    rfl
  · have hdisj :=
      RibbonPlacement.disjoint_dartInterval B
        (v := G.dartVertex d) (d := d) (e := k)
        rfl hv.symm hdk
    rw [Set.disjoint_left] at hdisj
    have hmemd :
        RibbonPlacement.intervalStart B d + (t : ℝ) ∈
          RibbonPlacement.dartInterval B d :=
      ⟨by linarith, by linarith⟩
    have hmemk :
        RibbonPlacement.intervalStart B d + (t : ℝ) ∈
          RibbonPlacement.dartInterval B k := by
      rw [hx]
      exact ⟨by linarith, by linarith⟩
    exact False.elim (hdisj hmemd hmemk)

private theorem attachmentPoint_lt_intervalEnd_of_idxOf_le
    (B : RibbonBlueprint G)
    {v : G.Vertex} {k q : G.Dart}
    (hk : G.dartVertex k = v) (hq : G.dartVertex q = v)
    {u : RibbonBandGluing.AttachmentParam B k}
    (hu : (u : ℝ) < B.dartWidth k)
    (hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ≤
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q) :
    RibbonPlacement.intervalStart B k + (u : ℝ) <
      RibbonPlacement.intervalStart B q + B.dartWidth q := by
  have hkmem :
      k ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v k).mpr hk
  rcases hidx.eq_or_lt with heq | hlt
  · have hkq : k = q :=
      (List.idxOf_inj hkmem).mp heq
    subst q
    simpa [add_comm] using
      add_lt_add_left hu (RibbonPlacement.intervalStart B k)
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hk hq hlt
    have hw := B.width_pos q.1
    unfold RibbonBlueprint.dartWidth at hu hsep ⊢
    linarith

private theorem intervalStart_lt_attachmentPoint_of_idxOf_le
    (B : RibbonBlueprint G)
    {v : G.Vertex} {s k : G.Dart}
    (hs : G.dartVertex s = v) (hk : G.dartVertex k = v)
    {u : RibbonBandGluing.AttachmentParam B k}
    (hu : 0 < (u : ℝ))
    (hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s ≤
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k) :
    RibbonPlacement.intervalStart B s <
      RibbonPlacement.intervalStart B k + (u : ℝ) := by
  have hsmem :
      s ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v s).mpr hs
  rcases hidx.eq_or_lt with heq | hlt
  · have hsk : s = k :=
      (List.idxOf_inj hsmem).mp heq
    subst k
    linarith
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hs hk hlt
    have hw := B.width_pos s.1
    unfold RibbonBlueprint.dartWidth at hsep
    linarith

theorem squareArc_nonwrap_index
    (B : RibbonBlueprint G) (d : G.Dart)
    (h :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d) :
    let q := G.reverseDart d
    let s := FaceCycles.facePerm B.rotationSystem d
    let v := G.dartVertex q
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q =
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 ∧
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 <
        (RotationCycles.cyclicDarts B.rotationSystem v).length := by
  dsimp only
  let q := G.reverseDart d
  let s := FaceCycles.facePerm B.rotationSystem d
  let v := G.dartVertex q
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr rfl
  have hsv : G.dartVertex s = v := by
    have hvertex :=
      B.rotationSystem.rotation_vertex
        (B.rotationSystem.rotation.symm q)
    rw [B.rotationSystem.rotation.apply_symm_apply] at hvertex
    exact hvertex.symm
  have hcases :=
    RotationCycles.inverseRotation_index_cases
      B.rotationSystem v q hqmem
  have hsrot : B.rotationSystem.rotation.symm q = s := rfl
  rw [hsrot] at hcases
  rcases hcases with hnext | hwrap
  · exact hnext
  · exfalso
    have hqv : G.dartVertex q = v := rfl
    by_cases hqs : q = s
    · subst s
      have hw := B.width_pos q.1
      unfold RibbonBoundaryGeometry.incomingStart
        RibbonBoundaryGeometry.successorEnd at h
      rw [← hqs] at h
      unfold RibbonBlueprint.dartWidth at h
      linarith
    · have hsmem :
          s ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
        (RotationCycles.mem_cyclicDarts_iff
          B.rotationSystem v s).mpr hsv
      have hidxne :
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s ≠
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q := by
        intro heq
        exact hqs ((List.idxOf_inj hsmem).mp heq).symm
      have hsq :
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q <
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
        omega
      have hsep :=
        RibbonPlacement.interval_end_le_start_of_idxOf_lt B
          hqv hsv hsq
      have hsw := B.width_pos s.1
      have hqw := B.width_pos q.1
      unfold RibbonBoundaryGeometry.incomingStart
        RibbonBoundaryGeometry.successorEnd at h
      unfold RibbonBlueprint.dartWidth at hsep h
      linarith

theorem squareArc_wrap_index
    (B : RibbonBlueprint G) (d : G.Dart)
    (h :
      ¬ RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d) :
    let q := G.reverseDart d
    let s := FaceCycles.facePerm B.rotationSystem d
    let v := G.dartVertex q
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0 ∧
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length := by
  dsimp only
  let q := G.reverseDart d
  let s := FaceCycles.facePerm B.rotationSystem d
  let v := G.dartVertex q
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr rfl
  have hqv : G.dartVertex q = v := rfl
  have hsv : G.dartVertex s = v := by
    have hvertex :=
      B.rotationSystem.rotation_vertex
        (B.rotationSystem.rotation.symm q)
    rw [B.rotationSystem.rotation.apply_symm_apply] at hvertex
    exact hvertex.symm
  have hcases :=
    RotationCycles.inverseRotation_index_cases
      B.rotationSystem v q hqmem
  have hsrot : B.rotationSystem.rotation.symm q = s := rfl
  rw [hsrot] at hcases
  rcases hcases with hnext | hwrap
  · exfalso
    have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hsv hqv (by omega)
    unfold RibbonBoundaryGeometry.incomingStart
      RibbonBoundaryGeometry.successorEnd at h
    dsimp only [q, s] at hsep h
    exact h hsep
  · exact hwrap

theorem rawSquareAttach_ne_rawSquareBoundary
    (B : RibbonBlueprint G)
    {k : G.Dart}
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {i : Fin 6}
    {t : RibbonBandGluing.AttachmentParam B k}
    {u : SegmentParam B d i}
    (hi : i ≠ 0)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth k)
    (hu : 0 < (u : ℝ) ∧
      (u : ℝ) < segmentLength B d i) :
    rawSquare B (G.dartVertex k)
        (RibbonBandGluing.squareAttach B k t) ≠
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d i u) := by
  intro hraw
  have hv := congrArg (rawSquareVertex B) hraw
  have hx := congrArg (rawSquareCoordX B) hraw
  have hy := congrArg (rawSquareCoordY B) hraw
  simp only [rawSquareVertex, rawSquareCoordX, rawSquareCoordY,
    rawSquare, RibbonBandGluing.squareAttach,
    RibbonBandGluing.squarePoint, squareBoundary,
    Option.some.injEq] at hv hx hy
  let q := G.reverseDart (d : G.Dart)
  let s := FaceCycles.facePerm B.rotationSystem (d : G.Dart)
  let v := G.dartVertex q
  have hqv : G.dartVertex q = v := rfl
  have hsv : G.dartVertex s = v := by
    exact RibbonCellComplex.dartVertex_facePerm
      B.rotationSystem (d : G.Dart)
  have hkv : G.dartVertex k = v := by
    exact hv.trans hsv
  have hkmem :
      k ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v k).mpr hkv
  have hklt :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
        (RotationCycles.cyclicDarts B.rotationSystem v).length :=
    List.idxOf_lt_length_of_mem hkmem
  have hend1 := RibbonPlacement.interval_end_le_one B k
  have hstart0 := RibbonPlacement.intervalStart_nonneg B k
  by_cases hn :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d
  · have hnext := squareArc_nonwrap_index B (d : G.Dart) hn
    change
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q =
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 ∧
        _ at hnext
    fin_cases i
    · exact hi rfl
    · simp [squareBoundaryPoint, Fin.ext_iff] at hx
      have hleft :
          RibbonBoundaryGeometry.incomingStart B d =
            RibbonPlacement.intervalStart B q := rfl
      have hright :
          RibbonBoundaryGeometry.successorEnd B d =
            RibbonPlacement.intervalStart B s +
              B.dartWidth s := rfl
      by_cases hks :
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ≤
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s
      · have hupper :=
          attachmentPoint_lt_intervalEnd_of_idxOf_le B
            hkv hsv ht.2 hks
        rw [← hright] at hupper
        simp [segmentLength, Fin.ext_iff, hn] at hu
        linarith
      · have hqk :
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q ≤
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k := by
          omega
        have hlower :=
          intervalStart_lt_attachmentPoint_of_idxOf_le B
            hqv hkv ht.1 hqk
        rw [← hleft] at hlower
        linarith
    · simp [squareBoundaryPoint, Fin.ext_iff] at hx
      linarith
    · simp [squareBoundaryPoint, Fin.ext_iff] at hy
    · simp [squareBoundaryPoint, Fin.ext_iff] at hx
      unfold RibbonBlueprint.dartWidth at ht hend1
      linarith
    · simp [segmentLength, Fin.ext_iff, hn] at hu
      linarith
  · have hwrap := squareArc_wrap_index B (d : G.Dart) hn
    change
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0 ∧
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 =
          (RotationCycles.cyclicDarts B.rotationSystem v).length at hwrap
    fin_cases i
    · exact hi rfl
    · have hqzero :
          RibbonPlacement.intervalStart B q = 0 :=
        RibbonPlacement.intervalStart_eq_zero_of_idxOf_eq_zero
          B hqv hwrap.1
      change RibbonBoundaryGeometry.incomingStart B d = 0 at hqzero
      have hn' :
          ¬ RibbonBoundaryGeometry.successorEnd B d ≤ 0 := by
        simpa [hqzero] using hn
      simp [segmentLength, Fin.ext_iff, hqzero, hn'] at hu
      linarith [hu.1, hu.2]
    · simp [squareBoundaryPoint, Fin.ext_iff] at hx
      linarith
    · simp [squareBoundaryPoint, Fin.ext_iff] at hy
    · simp [squareBoundaryPoint, Fin.ext_iff] at hx
      unfold RibbonBlueprint.dartWidth at ht hend1
      linarith
    · simp [squareBoundaryPoint, Fin.ext_iff] at hx
      have hks :
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ≤
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
        omega
      have hupper :=
        attachmentPoint_lt_intervalEnd_of_idxOf_le B
          hkv hsv ht.2 hks
      have hright :
          RibbonBoundaryGeometry.successorEnd B d =
            RibbonPlacement.intervalStart B s +
              B.dartWidth s := rfl
      rw [← hright] at hupper
      simp [segmentLength, Fin.ext_iff, hn] at hu
      linarith

private theorem intervalStart_le_of_idxOf_le
    (B : RibbonBlueprint G)
    {v : G.Vertex} {a b : G.Dart}
    (ha : G.dartVertex a = v) (hb : G.dartVertex b = v)
    (hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf a ≤
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf b) :
    RibbonPlacement.intervalStart B a ≤
      RibbonPlacement.intervalStart B b := by
  have hamem :
      a ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v a).mpr ha
  rcases hidx.eq_or_lt with heq | hlt
  · have hab : a = b := (List.idxOf_inj hamem).mp heq
    subst b
    exact le_rfl
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        ha hb hlt
    have hw := B.width_pos a.1
    unfold RibbonBlueprint.dartWidth at hsep
    linarith

private theorem intervalEnd_le_of_idxOf_le
    (B : RibbonBlueprint G)
    {v : G.Vertex} {a b : G.Dart}
    (ha : G.dartVertex a = v) (hb : G.dartVertex b = v)
    (hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf a ≤
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf b) :
    RibbonPlacement.intervalStart B a + B.dartWidth a ≤
      RibbonPlacement.intervalStart B b + B.dartWidth b := by
  have hamem :
      a ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v a).mpr ha
  rcases hidx.eq_or_lt with heq | hlt
  · have hab : a = b := (List.idxOf_inj hamem).mp heq
    subst b
    exact le_rfl
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        ha hb hlt
    exact hsep.trans (le_add_of_nonneg_right (B.width_pos b.1).le)

private theorem dart_eq_of_last_indices
    (B : RibbonBlueprint G)
    {v : G.Vertex} {a b : G.Dart}
    (ha : G.dartVertex a = v) (hb : G.dartVertex b = v)
    (hala :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf a + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length)
    (halb :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf b + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length) :
    a = b := by
  have hamem :
      a ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v a).mpr ha
  apply (List.idxOf_inj hamem).mp
  omega

private theorem headGap_forces_squareArc_nonwrap
    (B : RibbonBlueprint G) (d : G.Dart)
    {t : SegmentParam B d 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d 1) :
    RibbonBoundaryGeometry.successorEnd B d ≤
      RibbonBoundaryGeometry.incomingStart B d := by
  by_contra hn
  have hwrap := squareArc_wrap_index B d hn
  let q := G.reverseDart d
  let v := G.dartVertex q
  change
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0 ∧
      _ at hwrap
  have hzero :
      RibbonPlacement.intervalStart B q = 0 :=
    RibbonPlacement.intervalStart_eq_zero_of_idxOf_eq_zero
      B rfl hwrap.1
  have hincoming :
      RibbonBoundaryGeometry.incomingStart B d = 0 := hzero
  have hn' :
      ¬ RibbonBoundaryGeometry.successorEnd B d ≤ 0 := by
    simpa [hincoming] using hn
  simp [segmentLength, Fin.ext_iff, hincoming, hn'] at ht
  linarith [ht.1, ht.2]

private theorem tailGap_dart_eq_of_point_eq
    (B : RibbonBlueprint G)
    {d k : G.Dart}
    {t : SegmentParam B d 1}
    {u : SegmentParam B k 1}
    (hv :
      G.dartVertex (FaceCycles.facePerm B.rotationSystem d) =
        G.dartVertex (FaceCycles.facePerm B.rotationSystem k))
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d 1)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k 1)
    (hx :
      RibbonBoundaryGeometry.incomingStart B d - (t : ℝ) =
        RibbonBoundaryGeometry.incomingStart B k - (u : ℝ)) :
    d = k := by
  let q := G.reverseDart d
  let q' := G.reverseDart k
  let s := FaceCycles.facePerm B.rotationSystem d
  let s' := FaceCycles.facePerm B.rotationSystem k
  let v := G.dartVertex q
  have hqv : G.dartVertex q = v := rfl
  have hsv : G.dartVertex s = v :=
    RibbonCellComplex.dartVertex_facePerm B.rotationSystem d
  have hq'v : G.dartVertex q' = v := by
    calc
      G.dartVertex q' =
          G.dartVertex s' :=
        (RibbonCellComplex.dartVertex_facePerm
          B.rotationSystem k).symm
      _ = G.dartVertex s := hv.symm
      _ = v := hsv
  have hs'v : G.dartVertex s' = v :=
    (RibbonCellComplex.dartVertex_facePerm
      B.rotationSystem k).trans hq'v
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr hqv
  have hq'mem :
      q' ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q').mpr hq'v
  have hq'lt :=
    List.idxOf_lt_length_of_mem hq'mem
  have hqlt :=
    List.idxOf_lt_length_of_mem hqmem
  have hdn :=
    headGap_forces_squareArc_nonwrap B d ht
  have hkn :=
    headGap_forces_squareArc_nonwrap B k hu
  have hdidx := squareArc_nonwrap_index B d hdn
  have hkidx := squareArc_nonwrap_index B k hkn
  dsimp only at hdidx hkidx
  change
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q =
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 ∧
      _ at hdidx
  rw [hq'v] at hkidx
  change
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q' =
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s' + 1 ∧
      _ at hkidx
  have hnotlt :
      ¬ (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q <
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q' := by
    intro hqq'
    have hq_s' :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q ≤
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s' := by
      omega
    have hend :=
      intervalEnd_le_of_idxOf_le B hqv hs'v hq_s'
    have hxleft :
        RibbonBoundaryGeometry.incomingStart B d - (t : ℝ) <
          RibbonPlacement.intervalStart B q := by
      change RibbonPlacement.intervalStart B q - (t : ℝ) <
        RibbonPlacement.intervalStart B q
      linarith
    have hxright :
        RibbonPlacement.intervalStart B s' + B.dartWidth s' <
          RibbonBoundaryGeometry.incomingStart B k - (u : ℝ) := by
      have hu' := hu.2
      simp [segmentLength, Fin.ext_iff, hkn] at hu'
      change
        RibbonPlacement.intervalStart B s' + B.dartWidth s' <
          RibbonPlacement.intervalStart B q' - (u : ℝ)
      change
        (u : ℝ) <
          RibbonPlacement.intervalStart B q' -
            (RibbonPlacement.intervalStart B s' + B.dartWidth s') at hu'
      linarith
    have hqw : 0 < B.dartWidth q := B.width_pos q.1
    linarith
  have hnotgt :
      ¬ (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q' <
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q := by
    intro hq'q
    have hq'_s :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q' ≤
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
      omega
    have hend :=
      intervalEnd_le_of_idxOf_le B hq'v hsv hq'_s
    have hxleft :
        RibbonBoundaryGeometry.incomingStart B k - (u : ℝ) <
          RibbonPlacement.intervalStart B q' := by
      change RibbonPlacement.intervalStart B q' - (u : ℝ) <
        RibbonPlacement.intervalStart B q'
      linarith
    have hxright :
        RibbonPlacement.intervalStart B s + B.dartWidth s <
          RibbonBoundaryGeometry.incomingStart B d - (t : ℝ) := by
      have ht' := ht.2
      simp [segmentLength, Fin.ext_iff, hdn] at ht'
      change
        RibbonPlacement.intervalStart B s + B.dartWidth s <
          RibbonPlacement.intervalStart B q - (t : ℝ)
      change
        (t : ℝ) <
          RibbonPlacement.intervalStart B q -
            (RibbonPlacement.intervalStart B s + B.dartWidth s) at ht'
      linarith
    have hq'w : 0 < B.dartWidth q' := B.width_pos q'.1
    linarith
  have hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q =
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q' := by
    omega
  have hqq' : q = q' := (List.idxOf_inj hqmem).mp hidx
  exact (G.reverseDart.injective hqq')

private theorem nonTail_forces_squareArc_wrap
    (B : RibbonBlueprint G) (d : G.Dart)
    {i : Fin 6}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1)
    {t : SegmentParam B d i}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i) :
    ¬ RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d := by
  intro hn
  fin_cases i <;>
    simp [segmentLength, Fin.ext_iff, hn] at hi0 hi1 ht <;>
    linarith

private theorem nonTail_dart_eq_of_same_square
    (B : RibbonBlueprint G)
    {d k : G.Dart} {i l : Fin 6}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1)
    (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    {t : SegmentParam B d i}
    {u : SegmentParam B k l}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k l)
    (hv :
      G.dartVertex (FaceCycles.facePerm B.rotationSystem d) =
        G.dartVertex (FaceCycles.facePerm B.rotationSystem k)) :
    d = k := by
  let q := G.reverseDart d
  let q' := G.reverseDart k
  let v := G.dartVertex q
  have hqv : G.dartVertex q = v := rfl
  have hq'v : G.dartVertex q' = v := by
    calc
      G.dartVertex q' =
          G.dartVertex (FaceCycles.facePerm B.rotationSystem k) :=
        (RibbonCellComplex.dartVertex_facePerm
          B.rotationSystem k).symm
      _ = G.dartVertex (FaceCycles.facePerm B.rotationSystem d) :=
        hv.symm
      _ = v :=
        RibbonCellComplex.dartVertex_facePerm B.rotationSystem d
  have hdwrap :=
    squareArc_wrap_index B d
      (nonTail_forces_squareArc_wrap B d hi0 hi1 ht)
  have hkwrap :=
    squareArc_wrap_index B k
      (nonTail_forces_squareArc_wrap B k hl0 hl1 hu)
  dsimp only at hdwrap hkwrap
  rw [hq'v] at hkwrap
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr hqv
  have hqq' : q = q' :=
    (List.idxOf_inj hqmem).mp (hdwrap.1.trans hkwrap.1.symm)
  exact G.reverseDart.injective hqq'

private theorem tailGap_ne_headGap
    (B : RibbonBlueprint G)
    {d k : G.Dart}
    {t : SegmentParam B d 1}
    {u : SegmentParam B k 5}
    (hv :
      G.dartVertex (FaceCycles.facePerm B.rotationSystem d) =
        G.dartVertex (FaceCycles.facePerm B.rotationSystem k))
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d 1)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k 5) :
    RibbonBoundaryGeometry.incomingStart B d - (t : ℝ) ≠
      1 - (u : ℝ) := by
  intro hx
  let q := G.reverseDart d
  let q' := G.reverseDart k
  let s' := FaceCycles.facePerm B.rotationSystem k
  let v := G.dartVertex q
  have hqv : G.dartVertex q = v := rfl
  have hq'v : G.dartVertex q' = v := by
    calc
      G.dartVertex q' = G.dartVertex s' :=
        (RibbonCellComplex.dartVertex_facePerm
          B.rotationSystem k).symm
      _ = G.dartVertex (FaceCycles.facePerm B.rotationSystem d) :=
        hv.symm
      _ = v :=
        RibbonCellComplex.dartVertex_facePerm B.rotationSystem d
  have hs'v : G.dartVertex s' = v :=
    (RibbonCellComplex.dartVertex_facePerm
      B.rotationSystem k).trans hq'v
  have hkwrap :
      ¬ RibbonBoundaryGeometry.successorEnd B k ≤
          RibbonBoundaryGeometry.incomingStart B k :=
    nonTail_forces_squareArc_wrap B k
      (by decide) (by decide) hu
  have hkidx := squareArc_wrap_index B k hkwrap
  dsimp only at hkidx
  rw [hq'v] at hkidx
  change
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q' = 0 ∧
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s' + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length at hkidx
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr hqv
  have hqlt := List.idxOf_lt_length_of_mem hqmem
  have hq_s' :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q ≤
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s' := by
    omega
  have hend :=
    intervalEnd_le_of_idxOf_le B hqv hs'v hq_s'
  have hxleft :
      RibbonBoundaryGeometry.incomingStart B d - (t : ℝ) <
        RibbonPlacement.intervalStart B q + B.dartWidth q := by
    change RibbonPlacement.intervalStart B q - (t : ℝ) <
      RibbonPlacement.intervalStart B q + B.dartWidth q
    have hqw : 0 < B.dartWidth q := B.width_pos q.1
    linarith
  have hxright :
      RibbonPlacement.intervalStart B s' + B.dartWidth s' <
        1 - (u : ℝ) := by
    have hu' := hu.2
    simp [segmentLength, Fin.ext_iff, hkwrap] at hu'
    change
      (u : ℝ) <
        1 - (RibbonPlacement.intervalStart B s' + B.dartWidth s') at hu'
    linarith
  have hqw : 0 < B.dartWidth q := B.width_pos q.1
  linarith

private theorem squareBoundary_piece_eq_same_d
    (B : RibbonBlueprint G) (d : G.Dart)
    {i l : Fin 6}
    {t : SegmentParam B d i}
    {u : SegmentParam B d l}
    (hi : i ≠ 0) (hl : l ≠ 0)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B d l)
    (hp : squareBoundaryPoint B d i t =
      squareBoundaryPoint B d l u) :
    i = l ∧ HEq t u := by
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  have hti := segmentLength_le_one B d i
  have hlu := segmentLength_le_one B d l
  fin_cases i <;> fin_cases l
  all_goals simp [squareBoundaryPoint, Fin.ext_iff] at hx hy
  all_goals try { exact False.elim (hi rfl) }
  all_goals try { exact False.elim (hl rfl) }
  all_goals try { exfalso; linarith }
  all_goals try {
    exfalso
    by_cases hn :
        RibbonBoundaryGeometry.successorEnd B d ≤
          RibbonBoundaryGeometry.incomingStart B d
    all_goals simp [segmentLength, Fin.ext_iff, hn] at ht hu
    all_goals linarith
  }
  all_goals
    refine ⟨rfl, ?_⟩
    apply heq_subtype_of_coe_eq
    linarith

theorem partner_eq_of_rawSquareBoundary_eq
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {k : FaceDart B.rotationSystem f'}
    {i l : Fin 6}
    {t : SegmentParam B d i}
    {u : SegmentParam B k l}
    (hi : i ≠ 0) (hl : l ≠ 0)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < segmentLength B d i)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < segmentLength B k l)
    (hraw :
      rawSquare B
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (squareBoundary B d i t) =
        rawSquare B
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem k))
          (squareBoundary B k l u)) :
    rawCapTriangle B f d (capBaseSegment B f d i t) =
      rawCapTriangle B f' k (capBaseSegment B f' k l u) := by
  have hv := congrArg (rawSquareVertex B) hraw
  have hx := congrArg (rawSquareCoordX B) hraw
  have hy := congrArg (rawSquareCoordY B) hraw
  simp only [rawSquareVertex, rawSquareCoordX, rawSquareCoordY,
    rawSquare, squareBoundary, Option.some.injEq] at hv hx hy
  have hp :
      squareBoundaryPoint B (d : G.Dart) i t =
        squareBoundaryPoint B (k : G.Dart) l u :=
    Prod.ext hx hy
  have hti := segmentLength_le_one B (d : G.Dart) i
  have hlu := segmentLength_le_one B (k : G.Dart) l
  have hdk : (d : G.Dart) = (k : G.Dart) := by
    by_cases hi1 : i = 1
    · subst i
      fin_cases l
      · exact False.elim (hl rfl)
      · exact tailGap_dart_eq_of_point_eq B hv ht hu
          (congrArg Prod.fst hp)
      · have hpy := congrArg Prod.snd hp
        simp [squareBoundaryPoint, Fin.ext_iff] at hpy
        linarith
      · have hpy := congrArg Prod.snd hp
        simp [squareBoundaryPoint, Fin.ext_iff] at hpy
      · have hpy := congrArg Prod.snd hp
        simp [squareBoundaryPoint, Fin.ext_iff] at hpy
        linarith
      · exact False.elim
          (tailGap_ne_headGap B hv ht hu
            (congrArg Prod.fst hp))
    · by_cases hl1 : l = 1
      · subst l
        fin_cases i
        · exact False.elim (hi rfl)
        · exact False.elim (hi1 rfl)
        · have hpy := congrArg Prod.snd hp
          simp [squareBoundaryPoint, Fin.ext_iff] at hpy
          linarith
        · have hpy := congrArg Prod.snd hp
          simp [squareBoundaryPoint, Fin.ext_iff] at hpy
        · have hpy := congrArg Prod.snd hp
          simp [squareBoundaryPoint, Fin.ext_iff] at hpy
          linarith
        · exact False.elim
            (tailGap_ne_headGap B hv.symm hu ht
              (congrArg Prod.fst hp).symm)
      · exact
          nonTail_dart_eq_of_same_square B
            hi hi1 hl hl1 ht hu hv
  have hff' : f = f' := by
    calc
      f = B.rotationSystem.faceOf (d : G.Dart) := d.property.symm
      _ = B.rotationSystem.faceOf (k : G.Dart) := congrArg _ hdk
      _ = f' := k.property
  subst f'
  have hdkeq : d = k := Subtype.ext hdk
  subst k
  rcases squareBoundary_piece_eq_same_d B (d : G.Dart)
      hi hl ht hu hp with ⟨hil, htu⟩
  subst l
  have htueq : t = u := eq_of_heq htu
  subst u
  rfl

theorem rawIsolatedSquareSide_ne_rawSquareAttach
    (B : RibbonBlueprint G)
    {v : IsolatedVertex G} {i : Fin 4}
    {t : Set.Icc (0 : ℝ) 1}
    {d : G.Dart}
    {u : RibbonBandGluing.AttachmentParam B d} :
    rawSquare B v (squareSide i t) ≠
      rawSquare B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d u) := by
  intro h
  have hv := congrArg (rawSquareVertex B) h
  simp only [rawSquareVertex, rawSquare, Option.some.injEq] at hv
  exact v.property d hv.symm

theorem rawIsolatedSquareSide_ne_rawSquareBoundary
    (B : RibbonBlueprint G)
    {v : IsolatedVertex G} {i : Fin 4}
    {t : Set.Icc (0 : ℝ) 1}
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {l : Fin 6} {u : SegmentParam B d l} :
    rawSquare B v (squareSide i t) ≠
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d l u) := by
  intro h
  have hv := congrArg (rawSquareVertex B) h
  simp only [rawSquareVertex, rawSquare, Option.some.injEq] at hv
  exact v.property (FaceCycles.facePerm B.rotationSystem d) hv.symm

private def rawIsolatedVertex
    (B : RibbonBlueprint G) :
    RawCell B → Option G.Vertex
  | Sum.inr (Sum.inr (Sum.inr p)) => some p.1
  | _ => none

private noncomputable def rawIsolatedCoordX
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inr (Sum.inr (Sum.inr p)) => p.2.1.1
  | _ => 0

private noncomputable def rawIsolatedCoordY
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inr (Sum.inr (Sum.inr p)) => p.2.1.2
  | _ => 0

theorem partner_eq_of_rawIsolatedSquareSide_eq
    (B : RibbonBlueprint G)
    {v w : IsolatedVertex G} {i l : Fin 4}
    {t u : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1)
    (h :
      rawSquare B v (squareSide i t) =
        rawSquare B w (squareSide l u)) :
    rawIsolatedCap B v (oppositeSquareSide i t) =
      rawIsolatedCap B w (oppositeSquareSide l u) := by
  have hv := congrArg (rawSquareVertex B) h
  have hx := congrArg (rawSquareCoordX B) h
  have hy := congrArg (rawSquareCoordY B) h
  simp only [rawSquareVertex, rawSquareCoordX, rawSquareCoordY,
    rawSquare, Option.some.injEq] at hv hx hy
  have hvw : v = w := Subtype.ext hv
  subst w
  have hp : squareSide i t = squareSide l u := by
    apply Subtype.ext
    exact Prod.ext hx hy
  rcases squareSide_eq_of_interior ht hu hp with ⟨hil, htu⟩
  subst l
  subst u
  rfl

theorem partner_eq_of_rawIsolatedCapSide_eq
    (B : RibbonBlueprint G)
    {v w : IsolatedVertex G} {i l : Fin 4}
    {t u : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1)
    (h :
      rawIsolatedCap B v (oppositeSquareSide i t) =
        rawIsolatedCap B w (oppositeSquareSide l u)) :
    rawSquare B v (squareSide i t) =
      rawSquare B w (squareSide l u) := by
  have hv := congrArg (rawIsolatedVertex B) h
  have hx := congrArg (rawIsolatedCoordX B) h
  have hy := congrArg (rawIsolatedCoordY B) h
  simp only [rawIsolatedVertex, rawIsolatedCoordX,
    rawIsolatedCoordY, rawIsolatedCap, Option.some.injEq] at hv hx hy
  have hvw : v = w := Subtype.ext hv
  subst w
  have hp :
      oppositeSquareSide i t = oppositeSquareSide l u := by
    apply Subtype.ext
    exact Prod.ext hx hy
  rcases oppositeSquareSide_eq_of_interior ht hu hp with
    ⟨hil, htu⟩
  subst l
  subst u
  rfl
end PolygonalGlueIncidence
end SdpBounds
