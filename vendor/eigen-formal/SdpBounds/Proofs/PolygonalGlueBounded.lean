import SdpBounds.Proofs.PolygonalGlueIncidence

/-!
# Uniformly bounded polygonal gluing chains

Away from the finite set of polygon vertices, every open side occurrence
has a unique opposite occurrence.  This gives a uniform bound for the
equivalence chains defining the literal polygonal quotient.
-/

namespace SdpBounds
namespace PolygonalGlueBounded

open PolygonalSurfaceQuotient
open PolygonalGlueClosed
open PolygonalGlueIncidence
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

private def rawCellKind (B : RibbonBlueprint G) :
    RawCell B → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

syntax "contradict_raw_cell_kind" ident ident : tactic

macro_rules
  | `(tactic| contradict_raw_cell_kind $B $h) =>
    `(tactic|
      (exfalso;
       have hk := congrArg (rawCellKind $B) $h;
       norm_num [rawCellKind, rawSquare, rawBand, rawCapTriangle,
         rawIsolatedCap] at hk <;> omega))

syntax "solve_open_side_cases" ident ident ident ident : tactic

macro_rules
  | `(tactic| solve_open_side_cases $B $ht $hu $h) =>
    `(tactic|
      all_goals first
        | exact partner_eq_of_rawSquareAttach_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact partner_eq_of_rawBandAttach_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact False.elim
            (rawBandAttach_ne_rawBandLongBoundary $B
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (by simpa [IsInteriorParam, glueLength, segmentLength]
                using $hu) $h)
        | exact False.elim
            (rawBandAttach_ne_rawBandLongBoundary $B
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength, segmentLength]
                using $ht) (Eq.symm $h))
        | exact partner_eq_of_rawBandLongBoundary_eq $B
            (by simpa [IsInteriorParam, glueLength, segmentLength]
              using $ht)
            (by simpa [IsInteriorParam, glueLength, segmentLength]
              using $hu) $h
        | exact False.elim
            (rawSquareAttach_ne_rawSquareBoundary $B (by aesop)
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawSquareAttach_ne_rawSquareBoundary $B (by aesop)
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength] using $ht) (Eq.symm $h))
        | exact partner_eq_of_rawSquareBoundary_eq $B
            (by aesop) (by aesop)
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact False.elim
            (rawIsolatedSquareSide_ne_rawSquareAttach $B $h)
        | exact False.elim
            (rawIsolatedSquareSide_ne_rawSquareAttach $B (Eq.symm $h))
        | exact False.elim
            (rawIsolatedSquareSide_ne_rawSquareBoundary $B $h)
        | exact False.elim
            (rawIsolatedSquareSide_ne_rawSquareBoundary $B (Eq.symm $h))
        | exact partner_eq_of_rawIsolatedSquareSide_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact partner_eq_of_rawIsolatedCapSide_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact partner_eq_of_rawCapBaseZero_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact partner_eq_of_rawCapBasePositive_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact False.elim
            (rawCapBaseZero_ne_rawCapBasePositive $B
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawCapBaseZero_ne_rawCapBasePositive $B
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (Eq.symm $h))
        | exact partner_eq_of_rawFaceRightLeg_eq $B $h
        | exact partner_eq_of_rawSuccessorLeftLeg_eq $B $h
        | exact False.elim
            (rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior $B
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior $B
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength] using $ht) (Eq.symm $h))
        | exact False.elim
            (rawCapBase_ne_rawFaceRightLeg $B
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawCapBase_ne_rawFaceRightLeg $B
              (by simpa [IsInteriorParam, glueLength] using $ht) (Eq.symm $h))
        | exact False.elim
            (rawCapBase_ne_rawFaceLeftLeg $B
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawCapBase_ne_rawFaceLeftLeg $B
              (by simpa [IsInteriorParam, glueLength] using $ht) (Eq.symm $h))
        | (exfalso
           have hk := congrArg (rawCellKind $B) $h
           norm_num [rawCellKind, rawSquare, rawBand, rawCapTriangle,
             rawIsolatedCap] at hk
           try omega))

syntax "solve_band_cap_cases" ident ident ident ident : tactic

macro_rules
  | `(tactic| solve_band_cap_cases $B $ht $hu $h) =>
    `(tactic|
      all_goals first
        | exact False.elim
            (rawBandAttach_ne_rawBandLongBoundary $B
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength, segmentLength]
                using $ht) (Eq.symm $h))
        | exact partner_eq_of_rawBandLongBoundary_eq $B
            (by simpa [IsInteriorParam, glueLength, segmentLength]
              using $ht)
            (by simpa [IsInteriorParam, glueLength, segmentLength]
              using $hu) $h
        | exact partner_eq_of_rawCapBaseZero_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact False.elim
            (rawCapBaseZero_ne_rawCapBasePositive $B
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawCapBase_ne_rawFaceRightLeg $B
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawCapBase_ne_rawFaceLeftLeg $B
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | (exfalso
           have hk := congrArg (rawCellKind $B) $h
           norm_num [rawCellKind, rawSquare, rawBand, rawCapTriangle,
             rawIsolatedCap] at hk
           try omega))

syntax "solve_square_cap_cases" ident ident ident ident : tactic

macro_rules
  | `(tactic| solve_square_cap_cases $B $ht $hu $h) =>
    `(tactic|
      all_goals first
        | exact False.elim
            (rawSquareAttach_ne_rawSquareBoundary $B (by aesop)
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (Eq.symm $h))
        | exact partner_eq_of_rawSquareBoundary_eq $B
            (by aesop) (by aesop)
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact partner_eq_of_rawCapBasePositive_eq $B
            (by simpa [IsInteriorParam, glueLength] using $ht)
            (by simpa [IsInteriorParam, glueLength] using $hu) $h
        | exact False.elim
            (rawCapBaseZero_ne_rawCapBasePositive $B
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (Eq.symm $h))
        | exact False.elim
            (rawCapBase_ne_rawFaceRightLeg $B
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawCapBase_ne_rawFaceLeftLeg $B
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawIsolatedSquareSide_ne_rawSquareBoundary $B (Eq.symm $h))
        | (exfalso
           have hk := congrArg (rawCellKind $B) $h
           norm_num [rawCellKind, rawSquare, rawBand, rawCapTriangle,
             rawIsolatedCap] at hk
           try omega))

syntax "solve_cap_seam_cases" ident ident ident ident : tactic

macro_rules
  | `(tactic| solve_cap_seam_cases $B $ht $hu $h) =>
    `(tactic|
      all_goals first
        | exact partner_eq_of_rawFaceRightLeg_eq $B $h
        | exact partner_eq_of_rawSuccessorLeftLeg_eq $B $h
        | exact False.elim
            (rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior $B
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (by simpa [IsInteriorParam, glueLength] using $hu) $h)
        | exact False.elim
            (rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior $B
              (by simpa [IsInteriorParam, glueLength] using $hu)
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (Eq.symm $h))
        | exact False.elim
            (rawCapBase_ne_rawFaceRightLeg $B
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (Eq.symm $h))
        | exact False.elim
            (rawCapBase_ne_rawFaceLeftLeg $B
              (by simpa [IsInteriorParam, glueLength] using $ht)
              (Eq.symm $h))
        | (exfalso
           have hk := congrArg (rawCellKind $B) $h
           norm_num [rawCellKind, rawSquare, rawBand, rawCapTriangle,
             rawIsolatedCap] at hk
           try omega))

set_option maxHeartbeats 3000000 in
private theorem partner_eq_first_squareBand
    (B : RibbonBlueprint G) (d : G.Dart)
    {k : GlueIndex B} {right right' : Bool}
    {t : GlueParam B (Sum.inl d)} {u : GlueParam B k}
    (ht : IsInteriorParam t) (hu : IsInteriorParam u)
    (h : glueSide B (Sum.inl d) right t =
      glueSide B k right' u) :
    glueSide B (Sum.inl d) (!right) t =
      glueSide B k (!right') u := by
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ |
      ⟨f', e⟩ | ⟨w, l⟩ <;>
    cases right <;> cases right' <;>
    simp only [glueSide, glueLeft, glueRight, Bool.not_false,
      Bool.not_true] at h ⊢
  solve_open_side_cases B ht hu h

set_option maxHeartbeats 3000000 in
private theorem partner_eq_first_bandCap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {k : GlueIndex B} {right right' : Bool}
    {t : GlueParam B (Sum.inr (Sum.inl ⟨f, d⟩))}
    {u : GlueParam B k}
    (ht : IsInteriorParam t) (hu : IsInteriorParam u)
    (h : glueSide B (Sum.inr (Sum.inl ⟨f, d⟩)) right t =
      glueSide B k right' u) :
    glueSide B (Sum.inr (Sum.inl ⟨f, d⟩)) (!right) t =
      glueSide B k (!right') u := by
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ | ⟨f', e⟩ | ⟨w, l⟩
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawBandAttach_ne_rawBandLongBoundary B
          (by simpa [IsInteriorParam, glueLength] using hu)
          (by simpa [IsInteriorParam, glueLength, segmentLength]
            using ht) h.symm)
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · exact partner_eq_of_rawBandLongBoundary_eq B
        (by simpa [IsInteriorParam, glueLength, segmentLength] using ht)
        (by simpa [IsInteriorParam, glueLength, segmentLength] using hu) h
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · exact partner_eq_of_rawCapBaseZero_eq B
        (by simpa [IsInteriorParam, glueLength] using ht)
        (by simpa [IsInteriorParam, glueLength] using hu) h
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBaseZero_ne_rawCapBasePositive B
          (by simpa [IsInteriorParam, glueLength] using ht)
          (by simpa [IsInteriorParam, glueLength] using hu) h)
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBase_ne_rawFaceRightLeg B
          (by simpa [IsInteriorParam, glueLength] using hu) h)
    · exact False.elim
        (rawCapBase_ne_rawFaceLeftLeg B
          (by simpa [IsInteriorParam, glueLength] using hu) h)
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢ <;>
      contradict_raw_cell_kind B h

set_option maxHeartbeats 3000000 in
private theorem partner_eq_first_squareCap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    {k : GlueIndex B} {right right' : Bool}
    {t : GlueParam B
      (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))}
    {u : GlueParam B k}
    (ht : IsInteriorParam t) (hu : IsInteriorParam u)
    (h : glueSide B
        (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) right t =
      glueSide B k right' u) :
    glueSide B
        (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) (!right) t =
      glueSide B k (!right') u := by
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ | ⟨f', e⟩ | ⟨w, l⟩
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · exact False.elim
        (rawSquareAttach_ne_rawSquareBoundary B i.property.1
          (by simpa [IsInteriorParam, glueLength] using hu)
          (by simpa [IsInteriorParam, glueLength] using ht) h.symm)
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBaseZero_ne_rawCapBasePositive B
          (by simpa [IsInteriorParam, glueLength] using hu)
          (by simpa [IsInteriorParam, glueLength] using ht) h.symm)
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · exact partner_eq_of_rawSquareBoundary_eq B i.property.1 l.property.1
        (by simpa [IsInteriorParam, glueLength] using ht)
        (by simpa [IsInteriorParam, glueLength] using hu) h
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · exact partner_eq_of_rawCapBasePositive_eq B
        (by simpa [IsInteriorParam, glueLength] using ht)
        (by simpa [IsInteriorParam, glueLength] using hu) h
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBase_ne_rawFaceRightLeg B
          (by simpa [IsInteriorParam, glueLength] using hu) h)
    · exact False.elim
        (rawCapBase_ne_rawFaceLeftLeg B
          (by simpa [IsInteriorParam, glueLength] using hu) h)
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · exact False.elim
        (rawIsolatedSquareSide_ne_rawSquareBoundary B h.symm)
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h
    · contradict_raw_cell_kind B h

set_option maxHeartbeats 3000000 in
private theorem partner_eq_first_capSeam
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    {k : GlueIndex B} {right right' : Bool}
    {t : GlueParam B
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))}
    {u : GlueParam B k}
    (ht : IsInteriorParam t) (hu : IsInteriorParam u)
    (h : glueSide B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)))) right t =
      glueSide B k right' u) :
    glueSide B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)))) (!right) t =
      glueSide B k (!right') u := by
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ | ⟨f', e⟩ | ⟨w, l⟩
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢ <;>
      contradict_raw_cell_kind B h
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBase_ne_rawFaceRightLeg B
          (by simpa [IsInteriorParam, glueLength] using ht) h.symm)
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBase_ne_rawFaceLeftLeg B
          (by simpa [IsInteriorParam, glueLength] using ht) h.symm)
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBase_ne_rawFaceRightLeg B
          (by simpa [IsInteriorParam, glueLength] using ht) h.symm)
    · contradict_raw_cell_kind B h
    · exact False.elim
        (rawCapBase_ne_rawFaceLeftLeg B
          (by simpa [IsInteriorParam, glueLength] using ht) h.symm)
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢
    · exact partner_eq_of_rawFaceRightLeg_eq B h
    · exact False.elim
        (rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior B
          (by simpa [IsInteriorParam, glueLength] using ht)
          (by simpa [IsInteriorParam, glueLength] using hu) h)
    · exact False.elim
        (rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior B
          (by simpa [IsInteriorParam, glueLength] using hu)
          (by simpa [IsInteriorParam, glueLength] using ht) h.symm)
    · exact partner_eq_of_rawSuccessorLeftLeg_eq B h
  · cases right <;> cases right' <;>
      simp only [glueSide, glueLeft, glueRight, Bool.not_false,
        Bool.not_true] at h ⊢ <;>
      contradict_raw_cell_kind B h

set_option maxHeartbeats 3000000 in
private theorem partner_eq_first_isolatedCap
    (B : RibbonBlueprint G)
    (v : IsolatedVertex G) (i : Fin 4)
    {k : GlueIndex B} {right right' : Bool}
    {t : GlueParam B
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))))}
    {u : GlueParam B k}
    (ht : IsInteriorParam t) (hu : IsInteriorParam u)
    (h : glueSide B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))) right t =
      glueSide B k right' u) :
    glueSide B
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))) (!right) t =
      glueSide B k (!right') u := by
  rcases k with e | ⟨f', e⟩ | ⟨f', e, l⟩ |
      ⟨f', e⟩ | ⟨w, l⟩ <;>
    cases right <;> cases right' <;>
    simp only [glueSide, glueLeft, glueRight, Bool.not_false,
      Bool.not_true] at h ⊢
  solve_open_side_cases B ht hu h

/-- Equality of two strict-open side occurrences forces equality of their
opposite occurrences. -/
theorem partner_eq_of_glueSide_eq
    (B : RibbonBlueprint G)
    {j k : GlueIndex B} {right right' : Bool}
    {t : GlueParam B j} {u : GlueParam B k}
    (ht : IsInteriorParam t) (hu : IsInteriorParam u)
    (h : glueSide B j right t = glueSide B k right' u) :
    glueSide B j (!right) t = glueSide B k (!right') u := by
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ | ⟨f, d⟩ | ⟨v, i⟩
  · exact partner_eq_first_squareBand B d ht hu h
  · exact partner_eq_first_bandCap B f d ht hu h
  · exact partner_eq_first_squareCap B f d i ht hu h
  · exact partner_eq_first_capSeam B f d ht hu h
  · exact partner_eq_first_isolatedCap B v i ht hu h

/-- Each individual side occurrence is parametrized injectively. -/
theorem glueSide_injective
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) :
    Function.Injective (glueSide B j right) := by
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ | ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;>
    intro t u h <;>
    simp only [glueSide, glueLeft, glueRight] at h
  · apply (RibbonBandGluing.isometry_squareAttach B d).injective
    simpa [rawSquare] using h
  · apply (RibbonBandGluing.isometry_bandAttach B d).injective
    simpa [rawBand] using h
  · apply (bandLongBoundary_isometry B d).injective
    simpa [rawBand] using h
  · apply (capBaseSegment_isometry B f d 0).injective
    simpa [rawCapTriangle] using h
  · apply (squareBoundary_isometry B d i).injective
    simpa [rawSquare] using h
  · apply (capBaseSegment_isometry B f d i).injective
    simpa [rawCapTriangle] using h
  · apply (CapMetricGluing.faceRightLeg_isometry B f d).injective
    simpa [rawCapTriangle] using h
  · apply
      (CapMetricGluing.faceLeftLeg_isometry B f
        (CapCombinatorics.successor B.rotationSystem f d)).injective
    simpa [rawCapTriangle] using h
  · apply (squareSide_isometry i).injective
    simpa [rawSquare] using h
  · apply (oppositeSquareSide_isometry i).injective
    simpa [rawIsolatedCap] using h

/-- A symmetric elementary step is precisely passage from one occurrence
of a paired side to its opposite occurrence. -/
theorem symmStep_iff_exists_glueSide
    (B : RibbonBlueprint G) {x y : RawCell B} :
    ClosedRelationQuotient.SymmStep (ElementaryGlue B) x y ↔
      ∃ (j : GlueIndex B) (t : GlueParam B j) (right : Bool),
        x = glueSide B j right t ∧
          y = glueSide B j (!right) t := by
  constructor
  · rintro (h | h)
    · obtain ⟨j, t, rfl, rfl⟩ :=
        (elementaryGlue_iff_exists_index B).mp h
      exact ⟨j, t, false, rfl, rfl⟩
    · obtain ⟨j, t, rfl, rfl⟩ :=
        (elementaryGlue_iff_exists_index B).mp h
      exact ⟨j, t, true, rfl, rfl⟩
  · rintro ⟨j, t, right, rfl, rfl⟩
    cases right
    · exact Or.inl <|
        (elementaryGlue_iff_exists_index B).mpr
          ⟨j, t, rfl, rfl⟩
    · exact Or.inr <|
        (elementaryGlue_iff_exists_index B).mpr
          ⟨j, t, rfl, rfl⟩

/-- Besides the literal polygon vertices, include every point paired to a
vertex through any side occurrence.  This one-step saturation avoids any
assumption that different parametrized sides have disjoint endpoint sets. -/
noncomputable def glueExceptionalSet (B : RibbonBlueprint G) :
    Set (RawCell B) :=
  glueEndpointSet B ∪
    ⋃ j : GlueIndex B, ⋃ right : Bool,
      glueSide B j (!right) ''
        (glueSide B j right ⁻¹' glueEndpointSet B)

theorem glueExceptionalSet_finite (B : RibbonBlueprint G) :
    (glueExceptionalSet B).Finite := by
  apply (glueEndpointSet_finite B).union
  apply Set.finite_iUnion
  intro j
  apply Set.finite_iUnion
  intro right
  apply Set.Finite.image
  exact (glueEndpointSet_finite B).preimage
    (glueSide_injective B j right).injOn

private theorem endpoint_mem_exceptional
    (B : RibbonBlueprint G) {x : RawCell B}
    (hx : x ∈ glueEndpointSet B) :
    x ∈ glueExceptionalSet B :=
  Or.inl hx

private theorem partner_mem_exceptional_of_endpoint
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (t : GlueParam B j) (right : Bool)
    (hx : glueSide B j right t ∈ glueEndpointSet B) :
    glueSide B j (!right) t ∈ glueExceptionalSet B := by
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨j, Set.mem_iUnion.mpr ⟨right, ?_⟩⟩
  exact ⟨t, hx, rfl⟩

private theorem exceptional_partner_mem
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (t : GlueParam B j) (right : Bool)
    (hx : glueSide B j right t ∈ glueExceptionalSet B) :
    glueSide B j (!right) t ∈ glueExceptionalSet B := by
  rcases hx with hx | hx
  · exact partner_mem_exceptional_of_endpoint B j t right hx
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨other, hother⟩ := Set.mem_iUnion.mp hk
    obtain ⟨u, huEndpoint, huEq⟩ := hother
    by_cases ht : IsInteriorParam t
    · by_cases hu : IsInteriorParam u
      · apply endpoint_mem_exceptional B
        have hp := partner_eq_of_glueSide_eq B ht hu huEq.symm
        rw [hp]
        simpa using huEndpoint
      · obtain ⟨terminal, rfl⟩ :=
          eq_endpointParam_of_not_interior B k u hu
        apply partner_mem_exceptional_of_endpoint B j t right
        rw [← huEq]
        exact glueSide_endpoint_mem B k (!other) terminal
    · obtain ⟨terminal, rfl⟩ :=
        eq_endpointParam_of_not_interior B j t ht
      exact endpoint_mem_exceptional B
        (glueSide_endpoint_mem B j (!right) terminal)

theorem glueExceptional_partner_iff
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (t : GlueParam B j) (right : Bool) :
    glueSide B j right t ∈ glueExceptionalSet B ↔
      glueSide B j (!right) t ∈ glueExceptionalSet B := by
  constructor
  · exact exceptional_partner_mem B j t right
  · intro h
    have hp := exceptional_partner_mem B j t (!right) h
    simpa using hp

theorem elementaryGlue_preserves_exceptional
    (B : RibbonBlueprint G) {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    x ∈ glueExceptionalSet B ↔ y ∈ glueExceptionalSet B := by
  obtain ⟨j, t, rfl, rfl⟩ :=
    (elementaryGlue_iff_exists_index B).mp h
  simpa [glueSide] using
    (glueExceptional_partner_iff B j t false)

theorem unique_symmStep_off_exceptional
    (B : RibbonBlueprint G) {x y z : RawCell B}
    (hx : x ∉ glueExceptionalSet B)
    (hxy : ClosedRelationQuotient.SymmStep
      (ElementaryGlue B) x y)
    (hxz : ClosedRelationQuotient.SymmStep
      (ElementaryGlue B) x z) :
    y = z := by
  obtain ⟨j, t, right, hxt, hyt⟩ :=
    (symmStep_iff_exists_glueSide B).mp hxy
  obtain ⟨k, u, other, hxu, hzu⟩ :=
    (symmStep_iff_exists_glueSide B).mp hxz
  have ht : IsInteriorParam t := by
    by_contra ht
    obtain ⟨terminal, rfl⟩ :=
      eq_endpointParam_of_not_interior B j t ht
    apply hx
    apply endpoint_mem_exceptional B
    rw [hxt]
    exact glueSide_endpoint_mem B j right terminal
  have hu : IsInteriorParam u := by
    by_contra hu
    obtain ⟨terminal, rfl⟩ :=
      eq_endpointParam_of_not_interior B k u hu
    apply hx
    apply endpoint_mem_exceptional B
    rw [hxu]
    exact glueSide_endpoint_mem B k other terminal
  calc
    y = glueSide B j (!right) t := hyt
    _ = glueSide B k (!other) u :=
      partner_eq_of_glueSide_eq B ht hu (hxt.symm.trans hxu)
    _ = z := hzu.symm

/-- Away from polygon vertices, a quotient class consists of the point
itself and, when the point lies on an open side, its unique glued partner. -/
theorem eq_or_symmStep_of_eqvGen_off_exceptional
    (B : RibbonBlueprint G) {x y : RawCell B}
    (hxy : Relation.EqvGen (ElementaryGlue B) x y)
    (hx : x ∉ glueExceptionalSet B) :
    x = y ∨
      ClosedRelationQuotient.SymmStep
        (ElementaryGlue B) x y :=
  ClosedRelationQuotient.eq_or_symmStep_of_eqvGen_off_exceptional
    (elementaryGlue_preserves_exceptional B)
    (unique_symmStep_off_exceptional B) hxy hx

/-- At an interior, non-exceptional side occurrence, every symmetric
generating neighbor is the displayed opposite occurrence of that same
paired side.  This is the reusable local saturation statement for all
non-vertex seam charts. -/
theorem eq_partner_of_symmStep_glueSide
    (B : RibbonBlueprint G)
    (j : GlueIndex B) (t : GlueParam B j)
    (right : Bool)
    (ht : IsInteriorParam t)
    (hx :
      glueSide B j right t ∉ glueExceptionalSet B)
    {y : RawCell B}
    (hxy :
      ClosedRelationQuotient.SymmStep
        (ElementaryGlue B) (glueSide B j right t) y) :
    y = glueSide B j (!right) t := by
  obtain ⟨k, u, other, hself, hy⟩ :=
    (symmStep_iff_exists_glueSide B).mp hxy
  have hu : IsInteriorParam u := by
    by_contra hu
    obtain ⟨terminal, rfl⟩ :=
      eq_endpointParam_of_not_interior B k u hu
    apply hx
    rw [hself]
    exact endpoint_mem_exceptional B
      (glueSide_endpoint_mem B k other terminal)
  have hpartner :
      glueSide B j (!right) t =
        glueSide B k (!other) u :=
    partner_eq_of_glueSide_eq B ht hu hself
  exact hy.trans hpartner.symm

/-- Every equivalence proof in the literal polygonal gluing has a uniformly
bounded exact chain. -/
theorem exists_uniform_gluingBound (B : RibbonBlueprint G) :
    ∃ N : ℕ, ∀ {x y : RawCell B},
      Relation.EqvGen (ElementaryGlue B) x y →
        ∃ n ≤ N,
          ClosedRelationQuotient.ExactPath
            (ElementaryGlue B) n x y := by
  exact
    ClosedRelationQuotient.exists_uniform_bound_of_finite_exception
      (glueExceptionalSet_finite B)
      (elementaryGlue_preserves_exceptional B)
      (unique_symmStep_off_exceptional B)

/-- The complete equivalence relation defining the polygonal surface is
closed.  This explicit form, in addition to the resulting Hausdorff
instance, is used to shrink raw endpoint stars to saturated quotient
neighborhoods. -/
theorem isClosed_surfaceSetoidGraph (B : RibbonBlueprint G) :
    IsClosed {p : RawCell B × RawCell B |
      (SurfaceSetoid B) p.1 p.2} := by
  obtain ⟨N, hN⟩ := exists_uniform_gluingBound B
  exact ClosedRelationQuotient.isClosed_eqvGen_of_bounded
    (PolygonalGlueClosed.isClosed_elementaryGraph B) N hN

/-- The quotient of the literal finite polygonal gluing is Hausdorff. -/
theorem t2Space_polygonalSurface (B : RibbonBlueprint G) :
    T2Space (PolygonalSurface B) := by
  obtain ⟨N, hN⟩ := exists_uniform_gluingBound B
  exact t2Space_of_bounded_gluingChains B N hN

noncomputable instance polygonalSurfaceT2Space
    (B : RibbonBlueprint G) :
    T2Space (PolygonalSurface B) :=
  t2Space_polygonalSurface B

end PolygonalGlueBounded
end SdpBounds
