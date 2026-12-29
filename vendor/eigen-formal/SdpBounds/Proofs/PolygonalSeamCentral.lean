import SdpBounds.Proofs.PolygonalSeamCellMembership

/-!
# Central points of non-endpoint seam charts

At signed depth zero, every seam parameter is an interior parameter of
one literal paired side in the polygonal quotient.
-/

namespace SdpBounds
namespace PolygonalSeamCentral

open PolygonalFlatChartTypes
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- Inclusion of non-endpoint seam indices into the full family of paired
polygon sides. -/
def seamGlueIndex
    (B : RibbonBlueprint G) :
    SeamIndex B → PolygonalGlueClosed.GlueIndex B
  | Sum.inl d => Sum.inl d
  | Sum.inr (Sum.inl fd) =>
      Sum.inr (Sum.inl fd)
  | Sum.inr (Sum.inr (Sum.inl fdi)) =>
      Sum.inr (Sum.inr (Sum.inl fdi))
  | Sum.inr (Sum.inr (Sum.inr fd)) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl fd)))

theorem seamGlueIndex_injective
    (B : RibbonBlueprint G) :
    Function.Injective (seamGlueIndex B) := by
  intro s t h
  rcases s with d | fd | fdi | fd <;>
    rcases t with e | gd | gdi | gd <;>
    simp [seamGlueIndex] at h ⊢
  all_goals assumption

/-- Exact literal gluing witnesses for a zero-depth seam parameter. -/
theorem exists_central_glue_witness
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s)
    (hp : seamDepth B s p = 0) :
    ∃ t : PolygonalGlueClosed.GlueParam B (seamGlueIndex B s),
      PolygonalGlueClosed.IsInteriorParam t ∧
      ((seamPositiveRaw B s p =
          PolygonalGlueClosed.glueSide B
            (seamGlueIndex B s) false t ∧
        seamNegativeRaw B s p =
          PolygonalGlueClosed.glueSide B
            (seamGlueIndex B s) true t) ∨
       (seamPositiveRaw B s p =
          PolygonalGlueClosed.glueSide B
            (seamGlueIndex B s) true t ∧
        seamNegativeRaw B s p =
          PolygonalGlueClosed.glueSide B
            (seamGlueIndex B s) false t)) := by
  rcases s with d | s
  · change p.1.1.2 = 0 at hp
    obtain ⟨t, ht, hpos, hneg⟩ :=
      PolygonalSquareBandSeam.zero_raw_representatives
        B d p.1 hp
    exact ⟨t, ht, Or.inl ⟨hpos, hneg⟩⟩
  · rcases s with fd | s
    · change p.1.1.2 = 0 at hp
      obtain ⟨t, ht, hneg, hpos⟩ :=
        PolygonalBandCapSeam.zero_raw_representatives
          B fd.1 fd.2 p.1 hp
      exact ⟨t, ht, Or.inr ⟨hpos, hneg⟩⟩
    · rcases s with fdi | fd
      · change p.1.1.2 = 0 at hp
        obtain ⟨t, ht, hneg, hpos⟩ :=
          PolygonalSquareCapSeam.zero_raw_representatives
            B fdi.1 fdi.2.1 fdi.2.2 p.1 hp
        exact ⟨t, ht, Or.inr ⟨hpos, hneg⟩⟩
      · change p.1.1.2 = 0 at hp
        obtain ⟨t, ht, hpos, hneg⟩ :=
          PolygonalCapSeam.zero_raw_representatives
            B fd.1 fd.2 p.1 hp
        exact ⟨t, ht, Or.inl ⟨hpos, hneg⟩⟩

/-- The two canonical raw representatives of a central seam parameter
are the two occurrences of one quotient point. -/
theorem quotientMap_positive_eq_negative_of_depth_zero
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s)
    (hp : seamDepth B s p = 0) :
    quotientMap B (seamPositiveRaw B s p) =
      quotientMap B (seamNegativeRaw B s p) := by
  obtain ⟨t, _ht, hpair⟩ :=
    exists_central_glue_witness B s p hp
  rcases hpair with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
  · rw [hpos, hneg]
    exact PolygonalGlueClosed.quotientMap_glueSide_eq
      B (seamGlueIndex B s) t false true
  · rw [hpos, hneg]
    exact PolygonalGlueClosed.quotientMap_glueSide_eq
      B (seamGlueIndex B s) t true false

theorem seamPositiveRaw_not_exceptional
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s) :
    seamPositiveRaw B s p ∉
      PolygonalGlueBounded.glueExceptionalSet B := by
  rcases s with d | s
  · exact p.2
  · rcases s with fd | s
    · exact p.2
    · rcases s with fdi | fd <;> exact p.2

/-- The ordered pair of raw occurrences of an interior non-endpoint glued
side determines its seam index. -/
theorem seamGlueIndex_eq_of_pair_eq
    (B : RibbonBlueprint G)
    (s k : SeamIndex B)
    (t : PolygonalGlueClosed.GlueParam B (seamGlueIndex B s))
    (u : PolygonalGlueClosed.GlueParam B (seamGlueIndex B k))
    (ht : PolygonalGlueClosed.IsInteriorParam t)
    (hu : PolygonalGlueClosed.IsInteriorParam u)
    (hleft :
      PolygonalGlueClosed.glueSide B
          (seamGlueIndex B s) false t =
        PolygonalGlueClosed.glueSide B
          (seamGlueIndex B k) false u)
    (hright :
      PolygonalGlueClosed.glueSide B
          (seamGlueIndex B s) true t =
        PolygonalGlueClosed.glueSide B
          (seamGlueIndex B k) true u) :
    s = k := by
  rcases s with d | fd | fdi | fd <;>
    rcases k with e | gd | gdi | gd
  all_goals
    simp only [seamGlueIndex,
      PolygonalGlueClosed.glueSide,
      PolygonalGlueClosed.glueLeft,
      PolygonalGlueClosed.glueRight] at hleft hright
  all_goals have hleftRaw := hleft
  all_goals have hrightRaw := hright
  all_goals
    simp only [rawSquare, rawBand, rawCapTriangle,
      Sum.inl.injEq, Sum.inr.injEq] at hleft hright
  all_goals try simp at hleft
  all_goals try simp at hright
  case inl.inl =>
    rcases d with ⟨d, b⟩
    rcases e with ⟨e, c⟩
    rcases hright with ⟨rfl, hp⟩
    have hp' := eq_of_heq hp
    cases b <;> cases c <;>
      simp [RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint] at hp' ⊢
  case inr.inl.inr.inl =>
    rcases fd with ⟨f, d⟩
    rcases gd with ⟨g, e⟩
    rcases hright with ⟨rfl, hinner⟩
    have hinner' := eq_of_heq hinner
    have hde := (Sigma.mk.inj_iff.mp hinner').1
    apply congrArg
      (fun x : CapIndex B => Sum.inr (Sum.inl x))
    exact Sigma.ext rfl (hde ▸ HEq.rfl)

  case inr.inr.inl.inr.inr.inl =>
    rcases fdi with ⟨f, d, i⟩
    rcases gdi with ⟨g, e, l⟩
    have ht' :
        0 < (t : ℝ) ∧
          (t : ℝ) <
            RibbonBoundarySegments.segmentLength B d i := by
      simpa [PolygonalGlueClosed.IsInteriorParam,
        seamGlueIndex, PolygonalGlueClosed.glueLength] using ht
    have hu' :
        0 < (u : ℝ) ∧
          (u : ℝ) <
            RibbonBoundarySegments.segmentLength B e l := by
      simpa [PolygonalGlueClosed.IsInteriorParam,
        seamGlueIndex, PolygonalGlueClosed.glueLength] using hu
    obtain ⟨hfg, hde, hil, _htu⟩ :=
      PolygonalGlueIncidence.partner_eq_of_rawCapBase_eq
        B ht' hu' hrightRaw
    subst g
    have hde' : d = e := eq_of_heq hde
    subst e
    have hil' : i = l := Subtype.ext hil
    subst l
    rfl
  case inr.inr.inr.inr.inr.inr =>
    rcases fd with ⟨f, d⟩
    rcases gd with ⟨g, e⟩
    rcases hleft with ⟨rfl, hinner⟩
    have hinner' := eq_of_heq hinner
    have hde := (Sigma.mk.inj_iff.mp hinner').1
    apply congrArg
      (fun x : CapIndex B =>
        Sum.inr (Sum.inr (Sum.inr x)))
    exact Sigma.ext rfl (hde ▸ HEq.rfl)

/-- No two interior non-endpoint glued sides have their two raw
occurrences equal in reverse order. -/
theorem seamGlueIndex_not_crossed
    (B : RibbonBlueprint G)
    (s k : SeamIndex B)
    (t : PolygonalGlueClosed.GlueParam B (seamGlueIndex B s))
    (u : PolygonalGlueClosed.GlueParam B (seamGlueIndex B k))
    (ht : PolygonalGlueClosed.IsInteriorParam t)
    (hu : PolygonalGlueClosed.IsInteriorParam u)
    (hleft :
      PolygonalGlueClosed.glueSide B
          (seamGlueIndex B s) false t =
        PolygonalGlueClosed.glueSide B
          (seamGlueIndex B k) true u)
    (hright :
      PolygonalGlueClosed.glueSide B
          (seamGlueIndex B s) true t =
        PolygonalGlueClosed.glueSide B
          (seamGlueIndex B k) false u) :
    False := by
  rcases s with d | fd | fdi | fd <;>
    rcases k with e | gd | gdi | gd
  all_goals
    simp only [seamGlueIndex,
      PolygonalGlueClosed.glueSide,
      PolygonalGlueClosed.glueLeft,
      PolygonalGlueClosed.glueRight] at hleft hright
  all_goals have hleftRaw := hleft
  all_goals
    simp only [rawSquare, rawBand, rawCapTriangle,
      Sum.inl.injEq, Sum.inr.injEq] at hleft hright
  all_goals try simp at hleft
  all_goals try simp at hright
  case inr.inr.inr.inr.inr.inr =>
    have ht' :
        0 < (t : ℝ) ∧
          (t : ℝ) <
            RibbonBoundaryGeometry.capRadius B fd.1 := by
      simpa [PolygonalGlueClosed.IsInteriorParam,
        seamGlueIndex, PolygonalGlueClosed.glueLength] using ht
    have hu' :
        0 < (u : ℝ) ∧
          (u : ℝ) <
            RibbonBoundaryGeometry.capRadius B gd.1 := by
      simpa [PolygonalGlueClosed.IsInteriorParam,
        seamGlueIndex, PolygonalGlueClosed.glueLength] using hu
    exact
      (PolygonalGlueIncidence.rawFaceRightLeg_ne_rawFaceLeftLeg_of_interior
        B ht' hu') hleftRaw

private theorem symmStep_symm
    {α : Type*} {r : α → α → Prop} {x y : α}
    (h : ClosedRelationQuotient.SymmStep r x y) :
    ClosedRelationQuotient.SymmStep r y x := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem central_symmStep
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s)
    (hp : seamDepth B s p = 0) :
    ClosedRelationQuotient.SymmStep (ElementaryGlue B)
      (seamPositiveRaw B s p) (seamNegativeRaw B s p) := by
  obtain ⟨t, _ht, hside⟩ :=
    exists_central_glue_witness B s p hp
  apply (PolygonalGlueBounded.symmStep_iff_exists_glueSide B).2
  rcases hside with hside | hside
  · exact
      ⟨seamGlueIndex B s, t, false,
        hside.1, by simpa using hside.2⟩
  · exact
      ⟨seamGlueIndex B s, t, true,
        hside.1, by simpa using hside.2⟩

private theorem seamIndex_eq_of_central_raw_pair
    (B : RibbonBlueprint G)
    (s k : SeamIndex B)
    (p : SeamDomain B s) (q : SeamDomain B k)
    (hp : seamDepth B s p = 0)
    (hq : seamDepth B k q = 0)
    (hpair :
      (seamPositiveRaw B s p = seamPositiveRaw B k q ∧
        seamNegativeRaw B s p = seamNegativeRaw B k q) ∨
      (seamPositiveRaw B s p = seamNegativeRaw B k q ∧
        seamNegativeRaw B s p = seamPositiveRaw B k q)) :
    s = k := by
  obtain ⟨t, ht, hs⟩ :=
    exists_central_glue_witness B s p hp
  obtain ⟨u, hu, hk⟩ :=
    exists_central_glue_witness B k q hq
  rcases hs with hs | hs <;>
    rcases hk with hk | hk <;>
    rcases hpair with hpair | hpair
  · apply seamGlueIndex_eq_of_pair_eq B s k t u ht hu
    · exact hs.1.symm.trans (hpair.1.trans hk.1)
    · exact hs.2.symm.trans (hpair.2.trans hk.2)
  · exact False.elim
      (seamGlueIndex_not_crossed B s k t u ht hu
        (hs.1.symm.trans (hpair.1.trans hk.2))
        (hs.2.symm.trans (hpair.2.trans hk.1)))
  · exact False.elim
      (seamGlueIndex_not_crossed B s k t u ht hu
        (hs.1.symm.trans (hpair.1.trans hk.1))
        (hs.2.symm.trans (hpair.2.trans hk.2)))
  · apply seamGlueIndex_eq_of_pair_eq B s k t u ht hu
    · exact hs.1.symm.trans (hpair.1.trans hk.2)
    · exact hs.2.symm.trans (hpair.2.trans hk.1)
  · exact False.elim
      (seamGlueIndex_not_crossed B s k t u ht hu
        (hs.2.symm.trans (hpair.2.trans hk.2))
        (hs.1.symm.trans (hpair.1.trans hk.1)))
  · apply seamGlueIndex_eq_of_pair_eq B s k t u ht hu
    · exact hs.2.symm.trans (hpair.2.trans hk.1)
    · exact hs.1.symm.trans (hpair.1.trans hk.2)
  · apply seamGlueIndex_eq_of_pair_eq B s k t u ht hu
    · exact hs.2.symm.trans (hpair.2.trans hk.2)
    · exact hs.1.symm.trans (hpair.1.trans hk.1)
  · exact False.elim
      (seamGlueIndex_not_crossed B s k t u ht hu
        (hs.2.symm.trans (hpair.2.trans hk.1))
        (hs.1.symm.trans (hpair.1.trans hk.2)))

/-- Two zero-depth seam parameters representing the same quotient point
have the same seam index. -/
theorem seamIndex_eq_of_map_eq_of_depth_zero
    (B : RibbonBlueprint G)
    (s k : SeamIndex B)
    (p : SeamDomain B s) (q : SeamDomain B k)
    (hp : seamDepth B s p = 0)
    (hq : seamDepth B k q = 0)
    (hmap : seamMap B s p = seamMap B k q) :
    s = k := by
  have hquot :
      quotientMap B (seamPositiveRaw B s p) =
        quotientMap B (seamPositiveRaw B k q) := by
    rw [← seamMap_eq_positive B s p hp.ge,
      ← seamMap_eq_positive B k q hq.ge]
    exact hmap
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (seamPositiveRaw B s p)
        (seamPositiveRaw B k q) :=
    Quotient.exact hquot
  rcases
      PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
        B heqv (seamPositiveRaw_not_exceptional B s p)
    with hsame | hstep
  · have hsstep := central_symmStep B s p hp
    have hkstep := central_symmStep B k q hq
    have hkstep' :
        ClosedRelationQuotient.SymmStep (ElementaryGlue B)
          (seamPositiveRaw B s p)
          (seamNegativeRaw B k q) := by
      simpa [hsame] using hkstep
    have hneg :=
      PolygonalGlueBounded.unique_symmStep_off_exceptional
        B (seamPositiveRaw_not_exceptional B s p)
        hsstep hkstep'
    exact seamIndex_eq_of_central_raw_pair
      B s k p q hp hq (Or.inl ⟨hsame, hneg⟩)
  · have hsstep := central_symmStep B s p hp
    have hkstep := central_symmStep B k q hq
    have hnegPos :
        seamNegativeRaw B s p =
          seamPositiveRaw B k q :=
      PolygonalGlueBounded.unique_symmStep_off_exceptional
        B (seamPositiveRaw_not_exceptional B s p)
        hsstep hstep
    have hposNeg :
        seamPositiveRaw B s p =
          seamNegativeRaw B k q := by
      exact
        (PolygonalGlueBounded.unique_symmStep_off_exceptional
          B (seamPositiveRaw_not_exceptional B k q)
          hkstep (symmStep_symm hstep)).symm
    exact seamIndex_eq_of_central_raw_pair
      B s k p q hp hq (Or.inr ⟨hposNeg, hnegPos⟩)

end PolygonalSeamCentral
end SdpBounds
