import SdpBounds.Proofs.PolygonalGlueBounded

/-!
# Incidence of strict side points and polygonal endpoints

The finite endpoint set used in the quotient construction contains precisely
the vertices introduced by the straight-side subdivision.  This file proves
the geometric separation fact needed at those vertices: a point in the strict
interior of any paired side is not one of those endpoints.
-/

namespace SdpBounds
namespace PolygonalEndpointIncidence

open PolygonalSurfaceQuotient
open PolygonalGlueClosed
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

private def rawCellKind (B : RibbonBlueprint G) :
    RawCell B → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

private theorem unequal_raw_cell_kind
    (B : RibbonBlueprint G) {x y : RawCell B}
    (hkind : rawCellKind B x ≠ rawCellKind B y) :
    x ≠ y := by
  intro h
  exact hkind (congrArg (rawCellKind B) h)

private theorem rawBandAttach_ne_attachEndpoint
    (B : RibbonBlueprint G)
    {d : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    (e : G.Dart) (terminal : Bool) :
    rawBand B d.1 (RibbonBandGluing.bandAttach B d t) ≠
      rawBand B e.1
        (RibbonBandGluing.bandAttach B e
          (glueEndpointParam B (Sum.inl e) terminal)) := by
  intro h
  rcases d with ⟨d, b⟩
  rcases e with ⟨e, b'⟩
  rcases ht with ⟨ht0, ht1⟩
  cases b <;> cases b' <;> cases terminal <;>
    simp [rawBand, RibbonBandGluing.bandAttach,
      RibbonBandGluing.bandPoint, glueEndpointParam,
      glueLength] at h
  all_goals
    rcases h with ⟨rfl, hp⟩
    have hp' := congrArg Subtype.val (eq_of_heq hp)
    have hx := congrArg Prod.fst hp'
    have hy := congrArg Prod.snd hp'
    simp only [RibbonBlueprint.dartWidth] at ht1 hx hy
    linarith

private theorem rawBandAttach_ne_longEndpoint
    (B : RibbonBlueprint G)
    {d : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    {f : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f) (terminal : Bool) :
    rawBand B d.1 (RibbonBandGluing.bandAttach B d t) ≠
      rawBand B (e : G.Dart).1
        (bandLongBoundary B e
          (glueEndpointParam B
            (Sum.inr (Sum.inl ⟨f, e⟩)) terminal)) := by
  intro h
  rcases d with ⟨d, b⟩
  rcases e with ⟨⟨e, b'⟩, he⟩
  rcases ht with ⟨ht0, ht1⟩
  cases b <;> cases b' <;> cases terminal <;>
    simp [rawBand, RibbonBandGluing.bandAttach,
      RibbonBandGluing.bandPoint, bandLongBoundary,
      bandLongBoundaryPoint, glueEndpointParam,
      glueLength, segmentLength] at h
  all_goals
    rcases h with ⟨rfl, hp⟩
    have hp' := congrArg Subtype.val (eq_of_heq hp)
    have hx := congrArg Prod.fst hp'
    have hy := congrArg Prod.snd hp'
    simp only [RibbonBlueprint.dartWidth] at ht1 hx hy
    linarith

private theorem rawBandLong_ne_attachEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {t : SegmentParam B d 0}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (e : G.Dart) (terminal : Bool) :
    rawBand B (d : G.Dart).1 (bandLongBoundary B d t) ≠
      rawBand B e.1
        (RibbonBandGluing.bandAttach B e
          (glueEndpointParam B (Sum.inl e) terminal)) := by
  intro h
  rcases d with ⟨⟨d, b⟩, hd⟩
  rcases e with ⟨e, b'⟩
  rcases ht with ⟨ht0, ht1⟩
  cases b <;> cases b' <;> cases terminal <;>
    simp [rawBand, RibbonBandGluing.bandAttach,
      RibbonBandGluing.bandPoint, bandLongBoundary,
      bandLongBoundaryPoint, glueEndpointParam,
      glueLength, segmentLength] at h
  all_goals
    rcases h with ⟨rfl, hp⟩
    have hp' := congrArg Subtype.val (eq_of_heq hp)
    have hx := congrArg Prod.fst hp'
    have hy := congrArg Prod.snd hp'
    simp only [RibbonBlueprint.dartWidth] at hx hy
    linarith

private theorem rawBandLong_ne_longEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {t : SegmentParam B d 0}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f') (terminal : Bool) :
    rawBand B (d : G.Dart).1 (bandLongBoundary B d t) ≠
      rawBand B (e : G.Dart).1
        (bandLongBoundary B e
          (glueEndpointParam B
            (Sum.inr (Sum.inl ⟨f', e⟩)) terminal)) := by
  intro h
  rcases d with ⟨⟨d, b⟩, hd⟩
  rcases e with ⟨⟨e, b'⟩, he⟩
  rcases ht with ⟨ht0, ht1⟩
  cases b <;> cases b' <;> cases terminal <;>
    simp [rawBand, bandLongBoundary, bandLongBoundaryPoint,
      glueEndpointParam, glueLength, segmentLength] at h
  all_goals
    rcases h with ⟨rfl, hp⟩
    have hp' := congrArg Subtype.val (eq_of_heq hp)
    have hx := congrArg Prod.fst hp'
    have hy := congrArg Prod.snd hp'
    linarith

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

private theorem attachmentPoint_ne_endpoint
    (B : RibbonBlueprint G)
    {d e : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    (hv : G.dartVertex d = G.dartVertex e)
    (terminal : Bool) :
    RibbonPlacement.intervalStart B d + (t : ℝ) ≠
      RibbonPlacement.intervalStart B e +
        if terminal then B.dartWidth e else 0 := by
  intro hx
  rcases ht with ⟨ht0, ht1⟩
  have hdmem :
      d ∈ RotationCycles.cyclicDarts B.rotationSystem
        (G.dartVertex d) :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem (G.dartVertex d) d).mpr rfl
  cases terminal
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hx
    rcases lt_trichotomy
        ((RotationCycles.cyclicDarts B.rotationSystem
          (G.dartVertex d)).idxOf d)
        ((RotationCycles.cyclicDarts B.rotationSystem
          (G.dartVertex d)).idxOf e) with hde | hde | hde
    · have hsep :=
        RibbonPlacement.interval_end_le_start_of_idxOf_lt B
          (v := G.dartVertex d) (d := d) (e := e)
          rfl hv.symm hde
      linarith
    · have hdae : d = e := (List.idxOf_inj hdmem).mp hde
      subst e
      linarith
    · have hsep :=
        RibbonPlacement.interval_end_le_start_of_idxOf_lt B
          (v := G.dartVertex d) (d := e) (e := d)
          hv.symm rfl hde
      have hew := B.width_pos e.1
      unfold RibbonBlueprint.dartWidth at hsep
      linarith
  · simp only [↓reduceIte] at hx
    rcases lt_trichotomy
        ((RotationCycles.cyclicDarts B.rotationSystem
          (G.dartVertex d)).idxOf d)
        ((RotationCycles.cyclicDarts B.rotationSystem
          (G.dartVertex d)).idxOf e) with hde | hde | hde
    · have hsep :=
        RibbonPlacement.interval_end_le_start_of_idxOf_lt B
          (v := G.dartVertex d) (d := d) (e := e)
          rfl hv.symm hde
      have hew := B.width_pos e.1
      unfold RibbonBlueprint.dartWidth at ht1 hsep hx
      linarith
    · have hdae : d = e := (List.idxOf_inj hdmem).mp hde
      subst e
      linarith
    · have hsep :=
        RibbonPlacement.interval_end_le_start_of_idxOf_lt B
          (v := G.dartVertex d) (d := e) (e := d)
          hv.symm rfl hde
      linarith

private theorem rawSquareAttach_ne_attachEndpoint
    (B : RibbonBlueprint G)
    {d : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    (e : G.Dart) (terminal : Bool) :
    rawSquare B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d t) ≠
    rawSquare B (G.dartVertex e)
        (RibbonBandGluing.squareAttach B e
          (glueEndpointParam B (Sum.inl e) terminal)) := by
  intro h
  have hv := congrArg (rawSquareVertex B) h
  have hx := congrArg (rawSquareCoordX B) h
  simp only [rawSquareVertex, rawSquareCoordX, rawSquare,
    RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
    Option.some.injEq] at hv hx
  apply attachmentPoint_ne_endpoint B ht hv terminal
  cases terminal <;>
    simpa [glueEndpointParam, glueLength] using hx

noncomputable def segmentEndpointParam
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (terminal : Bool) :
    SegmentParam B d i :=
  if terminal then
    ⟨segmentLength B d i,
      segmentLength_nonneg B d i, le_rfl⟩
  else
    ⟨0, le_rfl, segmentLength_nonneg B d i⟩

theorem segmentEndpointParam_value
    (B : RibbonBlueprint G) (d : G.Dart) (i : Fin 6)
    (terminal : Bool) :
    ((segmentEndpointParam B d i terminal : SegmentParam B d i) : ℝ) =
      if terminal then segmentLength B d i else 0 := by
  cases terminal <;> rfl

private theorem rawSquareAttach_ne_boundaryEndpoint
    (B : RibbonBlueprint G)
    {d : G.Dart}
    {t : RibbonBandGluing.AttachmentParam B d}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < B.dartWidth d)
    {f : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f)
    (l : Fin 6) (terminal : Bool) :
    rawSquare B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d t) ≠
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem e))
        (squareBoundary B e l
          (segmentEndpointParam B e l terminal)) := by
  intro h
  have hv := congrArg (rawSquareVertex B) h
  have hx := congrArg (rawSquareCoordX B) h
  simp only [rawSquareVertex, rawSquareCoordX, rawSquare,
    RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
    squareBoundary, Option.some.injEq] at hv hx
  have hvrev :
      G.dartVertex d = G.dartVertex (G.reverseDart (e : G.Dart)) := by
    exact hv.trans
      (RibbonCellComplex.dartVertex_facePerm
        B.rotationSystem (e : G.Dart))
  have hstart :
      RibbonPlacement.intervalStart B d + (t : ℝ) ≠
        RibbonBoundaryGeometry.incomingStart B e :=
    by
      simpa [RibbonBoundaryGeometry.incomingStart] using
        attachmentPoint_ne_endpoint B ht hvrev false
  have hend :
      RibbonPlacement.intervalStart B d + (t : ℝ) ≠
        RibbonBoundaryGeometry.successorEnd B e :=
    by
      simpa [RibbonBoundaryGeometry.successorEnd] using
        attachmentPoint_ne_endpoint B ht hv true
  have hd0 := RibbonPlacement.intervalStart_nonneg B d
  have hd1 := RibbonPlacement.interval_end_le_one B d
  rcases ht with ⟨ht0, ht1⟩
  by_cases hw :
      RibbonBoundaryGeometry.successorEnd B e ≤
        RibbonBoundaryGeometry.incomingStart B e
  all_goals
    cases terminal <;> fin_cases l <;>
      simp [squareBoundaryPoint, segmentEndpointParam,
        segmentLength, hw, Fin.ext_iff] at hx <;>
      unfold RibbonBlueprint.dartWidth at ht1 hd1 <;>
      first
      | exact hstart hx
      | exact hend hx
      | linarith

private theorem rawSquareBoundary_ne_attachEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {i : Fin 6} {t : SegmentParam B d i}
    (hi : i ≠ 0)
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < segmentLength B d i)
    (e : G.Dart) (terminal : Bool) :
    rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d i t) ≠
      rawSquare B (G.dartVertex e)
        (RibbonBandGluing.squareAttach B e
          (glueEndpointParam B (Sum.inl e) terminal)) := by
  intro h
  have hv := congrArg (rawSquareVertex B) h
  have hx := congrArg (rawSquareCoordX B) h
  have hy := congrArg (rawSquareCoordY B) h
  simp only [rawSquareVertex, rawSquareCoordX, rawSquareCoordY,
    rawSquare, squareBoundary, RibbonBandGluing.squareAttach,
    RibbonBandGluing.squarePoint, Option.some.injEq] at hv hx hy
  let q := G.reverseDart (d : G.Dart)
  let s := FaceCycles.facePerm B.rotationSystem (d : G.Dart)
  let v := G.dartVertex q
  have hqv : G.dartVertex q = v := rfl
  have hsv : G.dartVertex s = v := by
    exact RibbonCellComplex.dartVertex_facePerm
      B.rotationSystem (d : G.Dart)
  have hev : G.dartVertex e = v := by
    exact hv.symm.trans hsv
  have hemem :
      e ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v e).mpr hev
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr hqv
  have hsmem :
      s ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v s).mpr hsv
  let z : ℝ :=
    RibbonPlacement.intervalStart B e +
      if terminal then B.dartWidth e else 0
  have hzstart : RibbonPlacement.intervalStart B e ≤ z := by
    dsimp [z]
    cases terminal
    · simp
    · simp only [↓reduceIte]
      exact le_add_of_nonneg_right (B.width_pos e.1).le
  have hzend :
      z ≤ RibbonPlacement.intervalStart B e + B.dartWidth e := by
    dsimp [z]
    cases terminal
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact le_add_of_nonneg_right (B.width_pos e.1).le
    · simp
  have hxz :
      (squareBoundaryPoint B d i t).1 = z := by
    cases terminal <;>
      simpa [z, glueEndpointParam, glueLength] using hx
  rcases ht with ⟨ht0, htL⟩
  by_cases hw :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d
  · have hidx :=
      PolygonalGlueIncidence.squareArc_nonwrap_index
        B (d : G.Dart) hw
    have hidx' :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q =
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 ∧
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 <
            (RotationCycles.cyclicDarts B.rotationSystem v).length := by
      simpa [q, s, v] using hidx
    clear hidx
    have hpartition :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf e ≤
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s ∨
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q ≤
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf e := by
      omega
    have hzle :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf e ≤
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s →
          z ≤ RibbonBoundaryGeometry.successorEnd B d := by
      intro hes
      rcases hes.eq_or_lt with hes | hes
      · have hes' : e = s := (List.idxOf_inj hemem).mp hes
        subst e
        exact hzend
      · have hsep :=
          RibbonPlacement.interval_end_le_start_of_idxOf_lt B
            hev hsv hes
        unfold RibbonBoundaryGeometry.successorEnd
        dsimp only [s] at hsep ⊢
        exact hzend.trans
          (hsep.trans (le_add_of_nonneg_right
            (by simpa [RibbonBlueprint.dartWidth] using
              (B.width_pos _).le)))
    have hgez :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q ≤
            (RotationCycles.cyclicDarts B.rotationSystem v).idxOf e →
          RibbonBoundaryGeometry.incomingStart B d ≤ z := by
      intro hqe
      rcases hqe.eq_or_lt with hqe | hqe
      · have hqe' : q = e := (List.idxOf_inj hqmem).mp hqe
        subst e
        exact hzstart
      · have hsep :=
          RibbonPlacement.interval_end_le_start_of_idxOf_lt B
            hqv hev hqe
        unfold RibbonBoundaryGeometry.incomingStart
        dsimp only [q] at hsep ⊢
        exact (le_add_of_nonneg_right
          (by simpa [RibbonBlueprint.dartWidth] using
            (B.width_pos q.1).le)).trans
          (hsep.trans hzstart)
    fin_cases i
    · exact hi rfl
    · simp [squareBoundaryPoint, segmentLength, hw,
        Fin.ext_iff] at htL hxz
      rcases hpartition with he | he
      · exact (by linarith [hzle he] : False)
      · exact (by linarith [hgez he] : False)
    · simp [segmentLength, hw, Fin.ext_iff] at htL
      linarith
    · simp [segmentLength, hw, Fin.ext_iff] at htL
      linarith
    · simp [segmentLength, hw, Fin.ext_iff] at htL
      linarith
    · simp [segmentLength, hw, Fin.ext_iff] at htL
      linarith
  · have hidx :=
      PolygonalGlueIncidence.squareArc_wrap_index
        B (d : G.Dart) hw
    have hidx' :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0 ∧
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 =
            (RotationCycles.cyclicDarts B.rotationSystem v).length := by
      simpa [q, s, v] using hidx
    clear hidx
    have hqle :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q ≤
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf e := by
      omega
    have hes :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf e ≤
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
      have helt :
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf e <
            (RotationCycles.cyclicDarts B.rotationSystem v).length :=
        List.idxOf_lt_length_of_mem hemem
      omega
    have hstartle :
        RibbonBoundaryGeometry.incomingStart B d ≤ z := by
      rcases hqle.eq_or_lt with hqe | hqe
      · have hqe' : q = e := (List.idxOf_inj hqmem).mp hqe
        subst e
        exact hzstart
      · have hsep :=
          RibbonPlacement.interval_end_le_start_of_idxOf_lt B
            hqv hev hqe
        unfold RibbonBoundaryGeometry.incomingStart
        dsimp only [q] at hsep ⊢
        exact (le_add_of_nonneg_right
          (by simpa [RibbonBlueprint.dartWidth] using
            (B.width_pos q.1).le)).trans
          (hsep.trans hzstart)
    have hzle :
        z ≤ RibbonBoundaryGeometry.successorEnd B d := by
      rcases hes.eq_or_lt with hes | hes
      · have hes' : e = s := (List.idxOf_inj hemem).mp hes
        subst e
        exact hzend
      · have hsep :=
          RibbonPlacement.interval_end_le_start_of_idxOf_lt B
            hev hsv hes
        unfold RibbonBoundaryGeometry.successorEnd
        dsimp only [s] at hsep ⊢
        exact hzend.trans
          (hsep.trans (le_add_of_nonneg_right
            (by simpa [RibbonBlueprint.dartWidth] using
              (B.width_pos _).le)))
    fin_cases i
    · exact hi rfl
    · simp [squareBoundaryPoint, segmentLength, hw,
        Fin.ext_iff] at htL hxz
      linarith
    · simp [squareBoundaryPoint, Fin.ext_iff] at hy
      linarith
    · simp [squareBoundaryPoint, Fin.ext_iff] at hy
    · simp [squareBoundaryPoint, segmentLength, hw,
        Fin.ext_iff] at htL hy
      linarith
    · simp [squareBoundaryPoint, segmentLength, hw,
        Fin.ext_iff] at htL hxz
      linarith

private noncomputable def unitEndpointParam
    (terminal : Bool) : Set.Icc (0 : ℝ) 1 :=
  if terminal then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

private theorem rawSquareBoundary_ne_squareSideEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {i : Fin 6} {t : SegmentParam B d i}
    (hi : i ≠ 0)
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < segmentLength B d i)
    (v : G.Vertex) (k : Fin 4) (terminal : Bool) :
    rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d i t) ≠
      rawSquare B v (squareSide k (unitEndpointParam terminal)) := by
  intro h
  have hx := congrArg (rawSquareCoordX B) h
  have hy := congrArg (rawSquareCoordY B) h
  simp only [rawSquareCoordX, rawSquareCoordY, rawSquare,
    squareBoundary] at hx hy
  rcases ht with ⟨ht0, htL⟩
  by_cases hw :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d
  all_goals
    cases terminal <;> fin_cases i <;> fin_cases k <;>
      simp [squareBoundaryPoint, squareSide, squareSidePoint,
        unitEndpointParam, segmentLength, hw, Fin.ext_iff] at htL hx hy <;>
      first
      | exact hi rfl
      | linarith [
          RibbonBoundaryGeometry.incomingStart_nonneg B d,
          RibbonBoundaryGeometry.incomingStart_le_one B d,
          RibbonBoundaryGeometry.successorEnd_nonneg B d,
          RibbonBoundaryGeometry.successorEnd_le_one B d]

theorem rawSquareBoundary_one_start_eq_attachStart
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f) :
    rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem e))
        (squareBoundary B e 1
          (segmentEndpointParam B e 1 false)) =
      rawSquare B (G.dartVertex (G.reverseDart (e : G.Dart)))
        (RibbonBandGluing.squareAttach B (G.reverseDart (e : G.Dart))
          (glueEndpointParam B
            (Sum.inl (G.reverseDart (e : G.Dart))) false)) := by
  rw [RibbonCellComplex.dartVertex_facePerm]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    norm_num [squareBoundary, squareBoundaryPoint,
      segmentEndpointParam, RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint, glueEndpointParam,
      RibbonBoundaryGeometry.incomingStart, Fin.ext_iff]

theorem rawSquareBoundary_one_end_eq_attachEnd
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f)
    (hw :
      RibbonBoundaryGeometry.successorEnd B e ≤
        RibbonBoundaryGeometry.incomingStart B e) :
    rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem e))
        (squareBoundary B e 1
          (segmentEndpointParam B e 1 true)) =
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem e))
        (RibbonBandGluing.squareAttach B
          (FaceCycles.facePerm B.rotationSystem (e : G.Dart))
          (glueEndpointParam B
            (Sum.inl
              (FaceCycles.facePerm B.rotationSystem (e : G.Dart))) true)) := by
  unfold RibbonBoundaryGeometry.successorEnd at hw
  simp only [FaceCycles.facePerm_apply] at hw
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    norm_num [squareBoundary, squareBoundaryPoint,
      segmentEndpointParam, segmentLength, hw,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
      glueEndpointParam, glueLength,
      RibbonBoundaryGeometry.successorEnd,
      Fin.ext_iff]

theorem rawSquareBoundary_five_end_eq_attachEnd
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f)
    (hw :
      ¬ RibbonBoundaryGeometry.successorEnd B e ≤
        RibbonBoundaryGeometry.incomingStart B e) :
    rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem e))
        (squareBoundary B e 5
          (segmentEndpointParam B e 5 true)) =
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem e))
        (RibbonBandGluing.squareAttach B
          (FaceCycles.facePerm B.rotationSystem (e : G.Dart))
          (glueEndpointParam B
            (Sum.inl
              (FaceCycles.facePerm B.rotationSystem (e : G.Dart))) true)) := by
  unfold RibbonBoundaryGeometry.successorEnd at hw
  simp only [FaceCycles.facePerm_apply] at hw
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    norm_num [squareBoundary, squareBoundaryPoint,
      segmentEndpointParam, segmentLength, hw,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
      glueEndpointParam, glueLength,
      RibbonBoundaryGeometry.successorEnd,
      Fin.ext_iff]

set_option maxHeartbeats 2000000 in
private theorem rawSquareBoundary_ne_boundaryEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {i : Fin 6} {t : SegmentParam B d i}
    (hi : i ≠ 0)
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < segmentLength B d i)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (l : Fin 6) (hl : l ≠ 0)
    (hlpos : 0 < segmentLength B e l)
    (terminal : Bool) :
    rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d i t) ≠
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem e))
        (squareBoundary B e l
          (segmentEndpointParam B e l terminal)) := by
  have hin :=
    rawSquareBoundary_ne_attachEndpoint B hi ht
      (G.reverseDart (e : G.Dart)) false
  have hout :=
    rawSquareBoundary_ne_attachEndpoint B hi ht
      (FaceCycles.facePerm B.rotationSystem (e : G.Dart)) true
  have hc0 :=
    rawSquareBoundary_ne_squareSideEndpoint B hi ht
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem e)) 0 false
  have hc1 :=
    rawSquareBoundary_ne_squareSideEndpoint B hi ht
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem e)) 1 false
  have hc2 :=
    rawSquareBoundary_ne_squareSideEndpoint B hi ht
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem e)) 2 false
  have hc3 :=
    rawSquareBoundary_ne_squareSideEndpoint B hi ht
      (G.dartVertex (FaceCycles.facePerm B.rotationSystem e)) 3 false
  intro h
  have hvertex :=
    RibbonCellComplex.dartVertex_facePerm
      B.rotationSystem (e : G.Dart)
  cases terminal <;> fin_cases l
  · exact hl rfl
  · apply hin
    exact h.trans (rawSquareBoundary_one_start_eq_attachStart B e)
  · apply hc0
    simpa [rawSquare, squareBoundary, squareBoundaryPoint,
      squareSide, squareSidePoint, unitEndpointParam,
      segmentEndpointParam, segmentLength] using h
  · apply hc3
    by_cases hw' :
        RibbonBoundaryGeometry.successorEnd B e ≤
          RibbonBoundaryGeometry.incomingStart B e
    · norm_num [segmentLength, hw', Fin.ext_iff] at hlpos
    · simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
  · apply hc2
    by_cases hw' :
        RibbonBoundaryGeometry.successorEnd B e ≤
          RibbonBoundaryGeometry.incomingStart B e
    · norm_num [segmentLength, hw', Fin.ext_iff] at hlpos
    · simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
  · apply hc1
    by_cases hw' :
        RibbonBoundaryGeometry.successorEnd B e ≤
          RibbonBoundaryGeometry.incomingStart B e
    · norm_num [segmentLength, hw', Fin.ext_iff] at hlpos
    · simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
  · exact hl rfl
  · by_cases hw' :
      RibbonBoundaryGeometry.successorEnd B e ≤
        RibbonBoundaryGeometry.incomingStart B e
    · apply hout
      exact h.trans (rawSquareBoundary_one_end_eq_attachEnd B e hw')
    · apply hc0
      simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
  · apply hc3
    by_cases hw' :
        RibbonBoundaryGeometry.successorEnd B e ≤
          RibbonBoundaryGeometry.incomingStart B e
    · norm_num [segmentLength, hw', Fin.ext_iff] at hlpos
    · simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
  · apply hc2
    by_cases hw' :
        RibbonBoundaryGeometry.successorEnd B e ≤
          RibbonBoundaryGeometry.incomingStart B e
    · norm_num [segmentLength, hw', Fin.ext_iff] at hlpos
    · simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
  · apply hc1
    by_cases hw' :
        RibbonBoundaryGeometry.successorEnd B e ≤
          RibbonBoundaryGeometry.incomingStart B e
    · norm_num [segmentLength, hw', Fin.ext_iff] at hlpos
    · simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
  · by_cases hw' :
      RibbonBoundaryGeometry.successorEnd B e ≤
        RibbonBoundaryGeometry.incomingStart B e
    · apply hc1
      simpa [rawSquare, squareBoundary, squareBoundaryPoint,
        squareSide, squareSidePoint, unitEndpointParam,
        segmentEndpointParam, segmentLength, hw'] using h
    · apply hout
      exact h.trans (rawSquareBoundary_five_end_eq_attachEnd B e hw')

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

private theorem rawCapBase_ne_baseEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {i : Fin 6} {t : SegmentParam B d i}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < segmentLength B d i)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (l : Fin 6) (terminal : Bool) :
    rawCapTriangle B f d (capBaseSegment B f d i t) ≠
      rawCapTriangle B f' e
        (capBaseSegment B f' e l
          (segmentEndpointParam B e l terminal)) := by
  intro h
  have hff := congrArg (rawCapFace B) h
  have hde := congrArg (rawCapDart B) h
  simp only [rawCapFace, rawCapDart, rawCapTriangle,
    Option.some.injEq] at hff hde
  subst f'
  have hde' : d = e := Subtype.ext hde
  subst e
  have hx := congrArg (rawCapCoordZero B) h
  simp only [rawCapCoordZero, rawCapTriangle,
    capBaseSegment, AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, Fin.isValue,
    smul_eq_mul] at hx
  have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
  field_simp [ne_of_gt hs] at hx
  have hoff :
      segmentOffset B d i + (t : ℝ) =
        segmentOffset B d l +
          (segmentEndpointParam B d l terminal : ℝ) := by
    linarith
  rw [segmentEndpointParam_value] at hoff
  let x : ℝ := t
  have hx0 : 0 < x := by
    exact ht.1
  have hxL : x < segmentLength B d i := by
    exact ht.2
  have hoffx :
      segmentOffset B d i + x =
        segmentOffset B d l +
          (if terminal then segmentLength B d l else 0) := by
    simpa [x] using hoff
  clear ht hoff
  have hin0 := RibbonBoundaryGeometry.incomingStart_nonneg B d
  have hin1 := RibbonBoundaryGeometry.incomingStart_le_one B d
  have hs0 := RibbonBoundaryGeometry.successorEnd_nonneg B d
  have hs1 := RibbonBoundaryGeometry.successorEnd_le_one B d
  by_cases hw :
      RibbonBoundaryGeometry.successorEnd B d ≤
        RibbonBoundaryGeometry.incomingStart B d
  all_goals
    cases terminal <;> fin_cases i <;> fin_cases l <;>
      simp [segmentOffset, segmentLength, hw, Fin.ext_iff] at hxL hoffx <;>
      linarith

private noncomputable def legEndpointParam
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (terminal : Bool) :
    CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f) :=
  if terminal then
    ⟨RibbonBoundaryGeometry.capRadius B f,
      (RibbonBoundaryGeometry.capRadius_pos B f).le, le_rfl⟩
  else
    ⟨0, le_rfl, (RibbonBoundaryGeometry.capRadius_pos B f).le⟩

private theorem rawRightLeg_end_eq_baseEnd
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f) :
    rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d
          (legEndpointParam B f true)) =
      rawCapTriangle B f d
        (capBaseSegment B f d 5
          (segmentEndpointParam B d 5 true)) := by
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hstep := RibbonBoundaryGeometry.faceStepLength_pos B d
  have hoff :
      segmentOffset B d 5 +
          (segmentEndpointParam B d 5 true : ℝ) =
        RibbonBoundaryGeometry.faceStepLength B d := by
    have hin0 := RibbonBoundaryGeometry.incomingStart_nonneg B d
    have hin1 := RibbonBoundaryGeometry.incomingStart_le_one B d
    have hs0 := RibbonBoundaryGeometry.successorEnd_nonneg B d
    have hs1 := RibbonBoundaryGeometry.successorEnd_le_one B d
    by_cases hw :
        RibbonBoundaryGeometry.successorEnd B d ≤
          RibbonBoundaryGeometry.incomingStart B d
    all_goals
      simp [segmentEndpointParam, segmentOffset, segmentLength,
        RibbonBoundaryGeometry.faceStepLength,
        RibbonBoundaryGeometry.squareArcLength, hw, Fin.ext_iff] <;>
      ring
  apply congrArg
  apply Subtype.ext
  ext j
  fin_cases j
  · simp [CapMetricGluing.faceRightLeg, CapMetricGluing.rightLeg,
      legEndpointParam, capBaseSegment, hoff,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_zero,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, Fin.ext_iff,
      smul_eq_mul, ne_of_gt hR, ne_of_gt hstep]
  · simp [CapMetricGluing.faceRightLeg, CapMetricGluing.rightLeg,
      legEndpointParam, capBaseSegment, hoff,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_one,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Fin.ext_iff, smul_eq_mul, ne_of_gt hR, ne_of_gt hstep]

private theorem rawLeftLeg_end_eq_baseStart
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f) :
    rawCapTriangle B f d
        (CapMetricGluing.faceLeftLeg B f d
          (legEndpointParam B f true)) =
      rawCapTriangle B f d
        (capBaseSegment B f d 0
          (segmentEndpointParam B d 0 false)) := by
  have hR := RibbonBoundaryGeometry.capRadius_pos B f
  have hstep := RibbonBoundaryGeometry.faceStepLength_pos B d
  apply congrArg
  apply Subtype.ext
  ext j
  fin_cases j
  · simp [CapMetricGluing.faceLeftLeg, CapMetricGluing.leftLeg,
      legEndpointParam, capBaseSegment, segmentEndpointParam,
      segmentOffset, AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_zero,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, Fin.ext_iff,
      smul_eq_mul, ne_of_gt hR, ne_of_gt hstep]
  · simp [CapMetricGluing.faceLeftLeg, CapMetricGluing.leftLeg,
      legEndpointParam, capBaseSegment, segmentEndpointParam,
      segmentOffset, AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_one,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Fin.ext_iff, smul_eq_mul, ne_of_gt hR, ne_of_gt hstep]

private theorem rawCapBase_ne_rightLegEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {i : Fin 6} {t : SegmentParam B d i}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < segmentLength B d i)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (terminal : Bool) :
    rawCapTriangle B f d (capBaseSegment B f d i t) ≠
      rawCapTriangle B f' e
        (CapMetricGluing.faceRightLeg B f' e
          (legEndpointParam B f' terminal)) := by
  cases terminal
  · intro h
    have hff := congrArg (rawCapFace B) h
    have hde := congrArg (rawCapDart B) h
    simp only [rawCapFace, rawCapDart, rawCapTriangle,
      Option.some.injEq] at hff hde
    subst f'
    have hde' : d = e := Subtype.ext hde
    subst e
    have hy := congrArg (rawCapCoordOne B) h
    simp only [rawCapCoordOne, rawCapTriangle] at hy
    have hR := RibbonBoundaryGeometry.capRadius_pos B f
    have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
    have htri :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
    have hH :=
      IsoscelesCapTriangle.height_pos hR hs.le htri
    simp [capBaseSegment, CapMetricGluing.faceRightLeg,
      CapMetricGluing.rightLeg, legEndpointParam,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_one,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Fin.ext_iff, smul_eq_mul, ne_of_gt hR] at hy
    linarith
  · intro h
    apply rawCapBase_ne_baseEndpoint B ht e 5 true
    exact h.trans (rawRightLeg_end_eq_baseEnd B e)

private theorem rawCapBase_ne_leftLegEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {i : Fin 6} {t : SegmentParam B d i}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < segmentLength B d i)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (terminal : Bool) :
    rawCapTriangle B f d (capBaseSegment B f d i t) ≠
      rawCapTriangle B f' e
        (CapMetricGluing.faceLeftLeg B f' e
          (legEndpointParam B f' terminal)) := by
  cases terminal
  · intro h
    have hff := congrArg (rawCapFace B) h
    have hde := congrArg (rawCapDart B) h
    simp only [rawCapFace, rawCapDart, rawCapTriangle,
      Option.some.injEq] at hff hde
    subst f'
    have hde' : d = e := Subtype.ext hde
    subst e
    have hy := congrArg (rawCapCoordOne B) h
    simp only [rawCapCoordOne, rawCapTriangle] at hy
    have hR := RibbonBoundaryGeometry.capRadius_pos B f
    have hs := RibbonBoundaryGeometry.faceStepLength_pos B d
    have htri :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
    have hH :=
      IsoscelesCapTriangle.height_pos hR hs.le htri
    simp [capBaseSegment, CapMetricGluing.faceLeftLeg,
      CapMetricGluing.leftLeg, legEndpointParam,
      AffineMap.lineMap_apply_module',
      IsoscelesCapTriangle.toEuclidean_apply_one,
      IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.apex, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Fin.ext_iff, smul_eq_mul, ne_of_gt hR] at hy
    linarith
  · intro h
    apply rawCapBase_ne_baseEndpoint B ht e 0 false
    exact h.trans (rawLeftLeg_end_eq_baseStart B e)

private theorem rawRightLeg_ne_rightLegEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < RibbonBoundaryGeometry.capRadius B f)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (terminal : Bool) :
    rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d t) ≠
      rawCapTriangle B f' e
        (CapMetricGluing.faceRightLeg B f' e
          (legEndpointParam B f' terminal)) := by
  intro h
  have hff := congrArg (rawCapFace B) h
  have hde := congrArg (rawCapDart B) h
  simp only [rawCapFace, rawCapDart, rawCapTriangle,
    Option.some.injEq] at hff hde
  subst f'
  have hde' : d = e := Subtype.ext hde
  subst e
  have hp := rawCapPoint_eq_of_eq B f d h
  have hparam :=
    (CapMetricGluing.faceRightLeg_isometry B f d).injective hp
  cases terminal
  · have hv := congrArg Subtype.val hparam
    simp [legEndpointParam] at hv
    linarith
  · have hv := congrArg Subtype.val hparam
    simp [legEndpointParam] at hv
    linarith

private theorem rawLeftLeg_ne_leftLegEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < RibbonBoundaryGeometry.capRadius B f)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (terminal : Bool) :
    rawCapTriangle B f d
        (CapMetricGluing.faceLeftLeg B f d t) ≠
      rawCapTriangle B f' e
        (CapMetricGluing.faceLeftLeg B f' e
          (legEndpointParam B f' terminal)) := by
  intro h
  have hff := congrArg (rawCapFace B) h
  have hde := congrArg (rawCapDart B) h
  simp only [rawCapFace, rawCapDart, rawCapTriangle,
    Option.some.injEq] at hff hde
  subst f'
  have hde' : d = e := Subtype.ext hde
  subst e
  have hp := rawCapPoint_eq_of_eq B f d h
  have hparam :=
    (CapMetricGluing.faceLeftLeg_isometry B f d).injective hp
  cases terminal
  · have hv := congrArg Subtype.val hparam
    simp [legEndpointParam] at hv
    linarith
  · have hv := congrArg Subtype.val hparam
    simp [legEndpointParam] at hv
    linarith

private theorem rawRightLeg_ne_leftLegEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < RibbonBoundaryGeometry.capRadius B f)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (terminal : Bool) :
    rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d t) ≠
      rawCapTriangle B f' e
        (CapMetricGluing.faceLeftLeg B f' e
          (legEndpointParam B f' terminal)) := by
  cases terminal
  · intro h
    apply rawRightLeg_ne_rightLegEndpoint B ht e false
    have hff := congrArg (rawCapFace B) h
    have hde := congrArg (rawCapDart B) h
    simp only [rawCapFace, rawCapDart, rawCapTriangle,
      Option.some.injEq] at hff hde
    subst f'
    have hde' : d = e := Subtype.ext hde
    subst e
    calc
      rawCapTriangle B f d
          (CapMetricGluing.faceRightLeg B f d t) =
          rawCapTriangle B f d
            (CapMetricGluing.faceLeftLeg B f d
              (legEndpointParam B f false)) := h
      _ = rawCapTriangle B f d
            (CapMetricGluing.faceRightLeg B f d
              (legEndpointParam B f false)) := by
        apply congrArg
        apply Subtype.ext
        ext j
        fin_cases j <;>
          simp [CapMetricGluing.faceRightLeg,
            CapMetricGluing.faceLeftLeg, CapMetricGluing.rightLeg,
            CapMetricGluing.leftLeg, legEndpointParam,
            AffineMap.lineMap_apply_module',
            IsoscelesCapTriangle.toEuclidean_apply_zero,
            IsoscelesCapTriangle.toEuclidean_apply_one,
            IsoscelesCapTriangle.leftBase,
            IsoscelesCapTriangle.rightBase,
            IsoscelesCapTriangle.apex, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
            Fin.ext_iff, smul_eq_mul]
  · exact PolygonalGlueIncidence.rawFaceRightLeg_ne_rawFaceLeftLeg
      B ht.1 (RibbonBoundaryGeometry.capRadius_pos B f')

private theorem rawLeftLeg_ne_rightLegEndpoint
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    {t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)}
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < RibbonBoundaryGeometry.capRadius B f)
    {f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f')
    (terminal : Bool) :
    rawCapTriangle B f d
        (CapMetricGluing.faceLeftLeg B f d t) ≠
      rawCapTriangle B f' e
        (CapMetricGluing.faceRightLeg B f' e
          (legEndpointParam B f' terminal)) := by
  cases terminal
  · intro h
    apply rawLeftLeg_ne_leftLegEndpoint B ht e false
    have hff := congrArg (rawCapFace B) h
    have hde := congrArg (rawCapDart B) h
    simp only [rawCapFace, rawCapDart, rawCapTriangle,
      Option.some.injEq] at hff hde
    subst f'
    have hde' : d = e := Subtype.ext hde
    subst e
    calc
      rawCapTriangle B f d
          (CapMetricGluing.faceLeftLeg B f d t) =
          rawCapTriangle B f d
            (CapMetricGluing.faceRightLeg B f d
              (legEndpointParam B f false)) := h
      _ = rawCapTriangle B f d
            (CapMetricGluing.faceLeftLeg B f d
              (legEndpointParam B f false)) := by
        apply congrArg
        apply Subtype.ext
        ext j
        fin_cases j <;>
          simp [CapMetricGluing.faceRightLeg,
            CapMetricGluing.faceLeftLeg, CapMetricGluing.rightLeg,
            CapMetricGluing.leftLeg, legEndpointParam,
            AffineMap.lineMap_apply_module',
            IsoscelesCapTriangle.toEuclidean_apply_zero,
            IsoscelesCapTriangle.toEuclidean_apply_one,
            IsoscelesCapTriangle.leftBase,
            IsoscelesCapTriangle.rightBase,
            IsoscelesCapTriangle.apex, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
            Fin.ext_iff, smul_eq_mul]
  · intro h
    exact PolygonalGlueIncidence.rawFaceRightLeg_ne_rawFaceLeftLeg
      B (RibbonBoundaryGeometry.capRadius_pos B f') ht.1 h.symm

private def rawIsolatedVertex
    (B : RibbonBlueprint G) :
    RawCell B → Option G.Vertex
  | Sum.inr (Sum.inr (Sum.inr p)) => some p.1
  | _ => none

private theorem rawIsolatedSquareSide_ne_endpoint
    (B : RibbonBlueprint G)
    {v : IsolatedVertex G} {i : Fin 4}
    {t : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (w : IsolatedVertex G) (l : Fin 4) (terminal : Bool) :
    rawSquare B v (squareSide i t) ≠
      rawSquare B w (squareSide l (unitEndpointParam terminal)) := by
  intro h
  have hv := congrArg (rawSquareVertex B) h
  simp only [rawSquareVertex, rawSquare, Option.some.injEq] at hv
  have hvw : v = w := Subtype.ext hv
  subst w
  apply PolygonalGlueIncidence.squareSide_interior_ne_endpoint
    ht terminal
  have hs :
      (⟨v, squareSide i t⟩ : SquareCells B) =
        ⟨v, squareSide l (unitEndpointParam terminal)⟩ :=
    Sum.inl.inj h
  have hp := eq_of_heq ((Sigma.mk.inj_iff).mp hs).2
  simpa [unitEndpointParam] using hp

private theorem rawIsolatedCapSide_ne_endpoint
    (B : RibbonBlueprint G)
    {v : IsolatedVertex G} {i : Fin 4}
    {t : Set.Icc (0 : ℝ) 1}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (w : IsolatedVertex G) (l : Fin 4) (terminal : Bool) :
    rawIsolatedCap B v (oppositeSquareSide i t) ≠
      rawIsolatedCap B w
        (oppositeSquareSide l (unitEndpointParam terminal)) := by
  intro h
  have hv := congrArg (rawIsolatedVertex B) h
  simp only [rawIsolatedVertex, rawIsolatedCap,
    Option.some.injEq] at hv
  have hvw : v = w := Subtype.ext hv
  subst w
  apply PolygonalGlueIncidence.oppositeSquareSide_interior_ne_endpoint
    ht terminal
  have hs :
      (⟨v, oppositeSquareSide i t⟩ : IsolatedCapCells B) =
        ⟨v, oppositeSquareSide l (unitEndpointParam terminal)⟩ :=
    Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
  have hp := eq_of_heq ((Sigma.mk.inj_iff).mp hs).2
  simpa [unitEndpointParam] using hp

private theorem glueEndpointParam_segment0
    (B : RibbonBlueprint G) (f' : B.rotationSystem.Face)
    (e : FaceDart B.rotationSystem f') (terminal : Bool) :
    glueEndpointParam B (Sum.inr (Sum.inl ⟨f', e⟩)) terminal =
      segmentEndpointParam B e 0 terminal := by
  cases terminal <;> rfl

private theorem glueEndpointParam_segmentPos
    (B : RibbonBlueprint G) (f' : B.rotationSystem.Face)
    (e : FaceDart B.rotationSystem f')
    (l : PositiveSquareSegment B f' e) (terminal : Bool) :
    glueEndpointParam B (Sum.inr (Sum.inr (Sum.inl ⟨f', e, l⟩))) terminal =
      segmentEndpointParam B e l terminal := by
  cases terminal <;> rfl

private theorem glueEndpointParam_leg
    (B : RibbonBlueprint G) (f' : B.rotationSystem.Face)
    (e : FaceDart B.rotationSystem f') (terminal : Bool) :
    glueEndpointParam B (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f', e⟩)))) terminal =
      legEndpointParam B f' terminal := by
  cases terminal <;> rfl

private theorem glueEndpointParam_unit
    (B : RibbonBlueprint G) (w : IsolatedVertex G) (l : Fin 4) (terminal : Bool) :
    glueEndpointParam B (Sum.inr (Sum.inr (Sum.inr (Sum.inr (w, l))))) terminal =
      unitEndpointParam terminal := by
  cases terminal <;> rfl

set_option maxHeartbeats 3000000 in
private theorem squareBandSide_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (d : G.Dart) (right : Bool)
    (t : GlueParam B (Sum.inl d))
    (ht : IsInteriorParam t) :
    glueSide B (Sum.inl d) right t ∉ glueEndpointSet B := by
  rintro ⟨⟨k, other, terminal⟩, h⟩
  rcases k with e | ⟨f, e⟩ | ⟨f, e, l⟩ |
      ⟨f, e⟩ | ⟨w, l⟩ <;>
    cases right <;> cases other <;>
    simp only [glueSide, glueLeft, glueRight,
      Bool.not_false, Bool.not_true,
      glueEndpointParam_segment0, glueEndpointParam_segmentPos,
      glueEndpointParam_leg, glueEndpointParam_unit] at h
  all_goals symm at h
  all_goals first
    | exact rawSquareAttach_ne_attachEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        e terminal h
    | exact rawBandAttach_ne_attachEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        e terminal h
    | exact rawBandAttach_ne_longEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        e terminal h
    | exact rawSquareAttach_ne_boundaryEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        e l terminal h
    | exact
        (PolygonalGlueIncidence.rawIsolatedSquareSide_ne_rawSquareAttach
          B h.symm)
    | (exfalso
       have hk := congrArg (rawCellKind B) h
       norm_num [rawCellKind, rawSquare, rawBand,
         rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk)

set_option maxHeartbeats 3000000 in
private theorem bandCapSide_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (right : Bool)
    (t : GlueParam B (Sum.inr (Sum.inl ⟨f, d⟩)))
    (ht : IsInteriorParam t) :
    glueSide B (Sum.inr (Sum.inl ⟨f, d⟩)) right t ∉
      glueEndpointSet B := by
  rintro ⟨⟨k, other, terminal⟩, h⟩
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ |
      ⟨f', e⟩ | ⟨w, l⟩ <;>
    cases right <;> cases other <;>
    simp only [glueSide, glueLeft, glueRight,
      glueEndpointParam_segment0, glueEndpointParam_segmentPos,
      glueEndpointParam_leg, glueEndpointParam_unit] at h
  all_goals symm at h
  all_goals first
    | exact rawBandLong_ne_attachEndpoint B
        (by simpa [IsInteriorParam, glueLength,
          segmentLength] using ht)
        e terminal h
    | exact rawBandLong_ne_longEndpoint B
        (by simpa [IsInteriorParam, glueLength,
          segmentLength] using ht)
        e terminal h
    | exact rawCapBase_ne_baseEndpoint B
        (by simpa [IsInteriorParam, glueLength,
          segmentLength] using ht)
        e 0 terminal h
    | exact rawCapBase_ne_baseEndpoint B
        (by simpa [IsInteriorParam, glueLength,
          segmentLength] using ht)
        e l terminal h
    | exact rawCapBase_ne_rightLegEndpoint B
        (by simpa [IsInteriorParam, glueLength,
          segmentLength] using ht)
        e terminal h
    | exact rawCapBase_ne_leftLegEndpoint B
        (by simpa [IsInteriorParam, glueLength,
          segmentLength] using ht)
        (CapCombinatorics.successor B.rotationSystem f' e)
        terminal h
    | (exfalso
       have hk := congrArg (rawCellKind B) h
       norm_num [rawCellKind, rawSquare, rawBand,
         rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk)

set_option maxHeartbeats 3000000 in
private theorem squareCapSide_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (right : Bool)
    (t : GlueParam B
      (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))))
    (ht : IsInteriorParam t) :
    glueSide B
        (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))
        right t ∉ glueEndpointSet B := by
  rintro ⟨⟨k, other, terminal⟩, h⟩
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ |
      ⟨f', e⟩ | ⟨w, l⟩ <;>
    cases right <;> cases other <;>
    simp only [glueSide, glueLeft, glueRight,
      glueEndpointParam_segment0, glueEndpointParam_segmentPos,
      glueEndpointParam_leg, glueEndpointParam_unit] at h
  all_goals symm at h
  all_goals first
    | exact rawSquareBoundary_ne_attachEndpoint B i.property.1
        (by simpa [IsInteriorParam, glueLength] using ht)
        e terminal h
    | exact rawSquareBoundary_ne_boundaryEndpoint B i.property.1
        (by simpa [IsInteriorParam, glueLength] using ht)
        e l l.property.1 l.property.2 terminal h
    | exact
        (PolygonalGlueIncidence.rawIsolatedSquareSide_ne_rawSquareBoundary
          B h.symm)
    | exact rawCapBase_ne_baseEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        e 0 terminal h
    | exact rawCapBase_ne_baseEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        e l terminal h
    | exact rawCapBase_ne_rightLegEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        e terminal h
    | exact rawCapBase_ne_leftLegEndpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        (CapCombinatorics.successor B.rotationSystem f' e)
        terminal h
    | (exfalso
       have hk := congrArg (rawCellKind B) h
       norm_num [rawCellKind, rawSquare, rawBand,
         rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk)

set_option maxHeartbeats 3000000 in
private theorem rightLeg_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f))
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < RibbonBoundaryGeometry.capRadius B f) :
    rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d t) ∉
      glueEndpointSet B := by
  rintro ⟨⟨k, other, terminal⟩, h⟩
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ |
      ⟨f', e⟩ | ⟨w, l⟩
  · cases other <;>
      simp only [glueSide, glueLeft, glueRight] at h <;>
      exfalso <;>
      have hk := congrArg (rawCellKind B) h <;>
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk
  · cases other
    · simp only [glueSide, glueLeft] at h
      exfalso
      have hk := congrArg (rawCellKind B) h
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk
    · simp only [glueSide, glueRight] at h
      exact
        (PolygonalGlueIncidence.rawCapBase_ne_rawFaceRightLeg B ht) h
  · cases other
    · simp only [glueSide, glueLeft] at h
      exfalso
      have hk := congrArg (rawCellKind B) h
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk
    · simp only [glueSide, glueRight] at h
      exact
        (PolygonalGlueIncidence.rawCapBase_ne_rawFaceRightLeg B ht) h
  · cases other
    · simp only [glueSide, glueLeft] at h
      apply rawRightLeg_ne_rightLegEndpoint B ht e terminal
      cases terminal <;> exact h.symm
    · simp only [glueSide, glueRight] at h
      apply rawRightLeg_ne_leftLegEndpoint B ht
        (CapCombinatorics.successor B.rotationSystem f' e) terminal
      cases terminal <;> exact h.symm
  · cases other <;>
      simp only [glueSide, glueLeft, glueRight] at h <;>
      exfalso <;>
      have hk := congrArg (rawCellKind B) h <;>
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk

set_option maxHeartbeats 3000000 in
private theorem leftLeg_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f))
    (ht : 0 < (t : ℝ) ∧
      (t : ℝ) < RibbonBoundaryGeometry.capRadius B f) :
    rawCapTriangle B f d
        (CapMetricGluing.faceLeftLeg B f d t) ∉
      glueEndpointSet B := by
  rintro ⟨⟨k, other, terminal⟩, h⟩
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ |
      ⟨f', e⟩ | ⟨w, l⟩
  · cases other <;>
      simp only [glueSide, glueLeft, glueRight] at h <;>
      exfalso <;>
      have hk := congrArg (rawCellKind B) h <;>
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk
  · cases other
    · simp only [glueSide, glueLeft] at h
      exfalso
      have hk := congrArg (rawCellKind B) h
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk
    · simp only [glueSide, glueRight] at h
      exact
        (PolygonalGlueIncidence.rawCapBase_ne_rawFaceLeftLeg B ht) h
  · cases other
    · simp only [glueSide, glueLeft] at h
      exfalso
      have hk := congrArg (rawCellKind B) h
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk
    · simp only [glueSide, glueRight] at h
      exact
        (PolygonalGlueIncidence.rawCapBase_ne_rawFaceLeftLeg B ht) h
  · cases other
    · simp only [glueSide, glueLeft] at h
      apply rawLeftLeg_ne_rightLegEndpoint B ht e terminal
      cases terminal <;> exact h.symm
    · simp only [glueSide, glueRight] at h
      apply rawLeftLeg_ne_leftLegEndpoint B ht
        (CapCombinatorics.successor B.rotationSystem f' e) terminal
      cases terminal <;> exact h.symm
  · cases other <;>
      simp only [glueSide, glueLeft, glueRight] at h <;>
      exfalso <;>
      have hk := congrArg (rawCellKind B) h <;>
      norm_num [rawCellKind, rawSquare, rawBand,
        rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk

private theorem capSeamSide_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (right : Bool)
    (t : GlueParam B
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)))))
    (ht : IsInteriorParam t) :
    glueSide B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
        right t ∉ glueEndpointSet B := by
  cases right
  · exact rightLeg_not_mem_endpointSet B f d t
      (by simpa [IsInteriorParam, glueLength] using ht)
  · exact leftLeg_not_mem_endpointSet B f
      (CapCombinatorics.successor B.rotationSystem f d) t
      (by simpa [IsInteriorParam, glueLength] using ht)

private theorem isolatedSide_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (v : IsolatedVertex G) (i : Fin 4)
    (right : Bool)
    (t : GlueParam B
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (v, i))))))
    (ht : IsInteriorParam t) :
    glueSide B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (v, i)))))
        right t ∉ glueEndpointSet B := by
  rintro ⟨⟨k, other, terminal⟩, h⟩
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ |
      ⟨f', e⟩ | ⟨w, l⟩ <;>
    cases right <;> cases other <;>
    simp only [glueSide, glueLeft, glueRight, glueEndpointParam_unit] at h
  all_goals first
    | exact
        (PolygonalGlueIncidence.rawIsolatedSquareSide_ne_rawSquareAttach
          B h.symm)
    | exact
        (PolygonalGlueIncidence.rawIsolatedSquareSide_ne_rawSquareBoundary
          B h.symm)
    | exact rawIsolatedSquareSide_ne_endpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        w l terminal h.symm
    | exact rawIsolatedCapSide_ne_endpoint B
        (by simpa [IsInteriorParam, glueLength] using ht)
        w l terminal h.symm
    | (exfalso
       have hk := congrArg (rawCellKind B) h
       norm_num [rawCellKind, rawSquare, rawBand,
         rawCapTriangle, rawIsolatedCap, Fin.ext_iff] at hk)

/-- A point in the strict interior of a paired polygon side is not a
polygonal endpoint.  Thus all endpoint singularities are disjoint from the
open flat seam charts. -/
theorem glueSide_interior_not_mem_endpointSet
    (B : RibbonBlueprint G)
    (j : GlueIndex B) (right : Bool)
    (t : GlueParam B j)
    (ht : IsInteriorParam t) :
    glueSide B j right t ∉ glueEndpointSet B := by
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩
  · exact squareBandSide_not_mem_endpointSet B d right t ht
  · exact bandCapSide_not_mem_endpointSet B f d right t ht
  · exact squareCapSide_not_mem_endpointSet B f d i right t ht
  · exact capSeamSide_not_mem_endpointSet B f d right t ht
  · exact isolatedSide_not_mem_endpointSet B v i right t ht

end PolygonalEndpointIncidence
end SdpBounds
