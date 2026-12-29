import SdpBounds.Proofs.PolygonalEndpointLink

/-!
# The two endpoint rays of an edge-band corner

This file performs the raw coordinate calculation for the rectangular band
cells.  Every band corner is the endpoint of exactly one short attachment
side and exactly one long cap side.  The definitions below record those two
flags without any geometric choice.
-/

namespace SdpBounds
namespace PolygonalEndpointBandRays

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

/-- Endpoint flag for the short side of the band indexed by a dart. -/
def bandAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    EndpointFlag B :=
  (Sum.inl d, true, terminal)

@[simp]
theorem rawPoint_bandAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rawPoint B (bandAttachFlag B d terminal) =
      rawBand B d.1
        (RibbonBandGluing.bandAttach B d
          (glueEndpointParam B (Sum.inl d) terminal)) :=
  rfl

/-- Endpoint flag for the long side of the band represented by a dart. -/
def bandLongFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    EndpointFlag B :=
  let f := B.rotationSystem.faceOf d
  let fd : FaceDart B.rotationSystem f := ⟨d, rfl⟩
  (Sum.inr (Sum.inl ⟨f, fd⟩), false, terminal)

/-- The long-side flag at the same rectangular corner as a short-side
endpoint. -/
def bandLongAtAttachCorner
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    EndpointFlag B :=
  bandLongFlag B
    (if terminal then d else G.reverseDart d) (!terminal)

/-- The short-side flag at the same rectangular corner as a long-side
endpoint. -/
def bandAttachAtLongCorner
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    EndpointFlag B :=
  bandAttachFlag B
    (if terminal then G.reverseDart d else d) (!terminal)

/-- The two explicit flags at a short-side endpoint have the same raw band
corner. -/
theorem rawPoint_bandLongAtAttachCorner
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rawPoint B (bandLongAtAttachCorner B d terminal) =
      rawPoint B (bandAttachFlag B d terminal) := by
  rcases d with ⟨e, right⟩
  cases right <;> cases terminal <;>
    simp [rawPoint, bandAttachFlag, bandLongAtAttachCorner,
      bandLongFlag, glueSide, glueLeft, glueRight,
      glueEndpointParam, glueLength, segmentLength,
      RibbonBandGluing.bandAttach, RibbonBandGluing.bandPoint,
      bandLongBoundary, bandLongBoundaryPoint,
      Multigraph.reverseDart, RibbonBlueprint.dartWidth, rawBand]

/-- The two explicit flags at a long-side endpoint have the same raw band
corner. -/
theorem rawPoint_bandAttachAtLongCorner
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rawPoint B (bandAttachAtLongCorner B d terminal) =
      rawPoint B (bandLongFlag B d terminal) := by
  rcases d with ⟨e, right⟩
  cases right <;> cases terminal <;>
    simp [rawPoint, bandAttachAtLongCorner, bandAttachFlag,
      bandLongFlag, glueSide, glueLeft, glueRight,
      glueEndpointParam, glueLength, segmentLength,
      RibbonBandGluing.bandAttach, RibbonBandGluing.bandPoint,
      bandLongBoundary, bandLongBoundaryPoint,
      Multigraph.reverseDart, RibbonBlueprint.dartWidth, rawBand]

/-- The two flags at a rectangular band corner are distinct. -/
theorem bandLongAtAttachCorner_ne
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    bandLongAtAttachCorner B d terminal ≠
      bandAttachFlag B d terminal := by
  intro h
  have hj := congrArg
    (fun p : EndpointFlag B => p.1) h
  simp [bandLongAtAttachCorner, bandLongFlag, bandAttachFlag] at hj

/-- The two flags at a rectangular band corner are distinct, with the
long-side flag written first. -/
theorem bandAttachAtLongCorner_ne
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    bandAttachAtLongCorner B d terminal ≠
      bandLongFlag B d terminal := by
  intro h
  have hj := congrArg
    (fun p : EndpointFlag B => p.1) h
  simp [bandAttachAtLongCorner, bandLongFlag, bandAttachFlag] at hj

private theorem bandAttachFlag_eq_of_rawPoint_eq
    (B : RibbonBlueprint G) (d k : G.Dart)
    (terminal otherTerminal : Bool)
    (h :
      rawPoint B (bandAttachFlag B k otherTerminal) =
        rawPoint B (bandAttachFlag B d terminal)) :
    bandAttachFlag B k otherTerminal =
      bandAttachFlag B d terminal := by
  have hdpos := B.width_pos d.1
  have hkpos := B.width_pos k.1
  rcases d with ⟨e, side⟩
  rcases k with ⟨e', otherSide⟩
  cases side <;> cases otherSide <;>
    cases terminal <;> cases otherTerminal <;>
    simp [rawPoint, bandAttachFlag, glueSide, glueRight,
      glueEndpointParam, glueLength,
      RibbonBandGluing.bandAttach, RibbonBandGluing.bandPoint,
      RibbonBlueprint.dartWidth, rawBand] at h
  all_goals
    rcases h with ⟨rfl, hp⟩
    have hp' := congrArg Subtype.val (eq_of_heq hp)
    have hx := congrArg Prod.fst hp'
    have hy := congrArg Prod.snd hp'
    simp only at hx hy
    try {rfl}
    all_goals exfalso
    all_goals first
      | exact zero_ne_one hx
      | exact one_ne_zero hx
      | linarith [hdpos, hkpos]

private theorem bandLongFlag_eq_of_rawPoint_eq
    (B : RibbonBlueprint G) (d k : G.Dart)
    (terminal otherTerminal : Bool)
    (h :
      rawPoint B (bandLongFlag B k otherTerminal) =
        rawPoint B (bandLongFlag B d terminal)) :
    bandLongFlag B k otherTerminal =
      bandLongFlag B d terminal := by
  have hdpos := B.width_pos d.1
  have hkpos := B.width_pos k.1
  rcases d with ⟨e, side⟩
  rcases k with ⟨e', otherSide⟩
  cases side <;> cases otherSide <;>
    cases terminal <;> cases otherTerminal <;>
    simp [rawPoint, bandLongFlag, glueSide, glueLeft,
      glueEndpointParam, glueLength, segmentLength,
      bandLongBoundary, bandLongBoundaryPoint, rawBand] at h
  all_goals
    rcases h with ⟨rfl, hp⟩
    have hp' := congrArg Subtype.val (eq_of_heq hp)
    have hx := congrArg Prod.fst hp'
    have hy := congrArg Prod.snd hp'
    simp only at hx hy
    try {rfl}
    all_goals exfalso
    all_goals first
      | exact zero_ne_one hx
      | exact one_ne_zero hx
      | linarith [hdpos, hkpos]

private theorem bandLongFlag_eq_matching_attach
    (B : RibbonBlueprint G) (d k : G.Dart)
    (terminal otherTerminal : Bool)
    (h :
      rawPoint B (bandLongFlag B k otherTerminal) =
        rawPoint B (bandAttachFlag B d terminal)) :
    bandLongFlag B k otherTerminal =
      bandLongAtAttachCorner B d terminal := by
  unfold bandLongAtAttachCorner
  apply bandLongFlag_eq_of_rawPoint_eq
  exact h.trans
    (rawPoint_bandLongAtAttachCorner B d terminal).symm

/-- An endpoint flag representing the same raw point as a band short-side
endpoint is one of the two explicitly displayed band flags. -/
theorem endpointFlag_eq_attach_or_longAtAttach
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (bandAttachFlag B d terminal)) :
    q = bandAttachFlag B d terminal ∨
      q = bandLongAtAttachCorner B d terminal := by
  rw [rawPoint_bandAttachFlag] at hq
  rcases q with ⟨j, right, otherTerminal⟩
  rcases j with k | j
  · cases right
    · exfalso
      have hk := congrArg (rawCellKind B) hq
      norm_num [rawCellKind, rawPoint, bandAttachFlag,
        glueSide, glueLeft, glueRight,
        rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
        rawPoint_bandAttachFlag] at hk <;> omega
    · left
      exact bandAttachFlag_eq_of_rawPoint_eq
        B d k terminal otherTerminal hq
  · rcases j with j | j
    · rcases j with ⟨f, k⟩
      cases right
      · right
        rcases k with ⟨k, hk⟩
        subst f
        have hflag :
            ((Sum.inr (Sum.inl
                ⟨B.rotationSystem.faceOf k, ⟨k, rfl⟩⟩),
              false, otherTerminal) : EndpointFlag B) =
              bandLongFlag B k otherTerminal := by
          simp [bandLongFlag]
        rw [hflag] at hq ⊢
        exact bandLongFlag_eq_matching_attach
          B d k terminal otherTerminal hq
      · exfalso
        have hk := congrArg (rawCellKind B) hq
        norm_num [rawCellKind, rawPoint, bandAttachFlag,
          glueSide, glueLeft, glueRight,
          rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
          rawPoint_bandAttachFlag] at hk <;> omega
    · rcases j with j | j
      · rcases j with ⟨f, k, i⟩
        cases right
        · exfalso
          have hk := congrArg (rawCellKind B) hq
          norm_num [rawCellKind, rawPoint, bandAttachFlag,
            glueSide, glueLeft, glueRight,
            rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
            rawPoint_bandAttachFlag] at hk <;> omega
        · exfalso
          have hk := congrArg (rawCellKind B) hq
          norm_num [rawCellKind, rawPoint, bandAttachFlag,
            glueSide, glueLeft, glueRight,
            rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
            rawPoint_bandAttachFlag] at hk <;> omega
      · rcases j with j | j
        · rcases j with ⟨f, k⟩
          cases right <;>
            exfalso <;>
            have hk := congrArg (rawCellKind B) hq <;>
            norm_num [rawCellKind, rawPoint, bandAttachFlag,
              glueSide, glueLeft, glueRight,
              rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
              rawPoint_bandAttachFlag] at hk <;> omega
        · rcases j with ⟨v, i⟩
          cases right
          · exfalso
            have hk := congrArg (rawCellKind B) hq
            norm_num [rawCellKind, rawPoint, bandAttachFlag,
              glueSide, glueLeft, glueRight,
              rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
              rawPoint_bandAttachFlag] at hk <;> omega
          · exfalso
            have hk := congrArg (rawCellKind B) hq
            norm_num [rawCellKind, rawPoint, bandAttachFlag,
              glueSide, glueLeft, glueRight,
              rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
              rawPoint_bandAttachFlag] at hk <;> omega

/-- The two endpoint flags at a band corner, bundled as rays of the
corresponding incident raw sector. -/
noncomputable def bandAttachCornerRay
    (B : RibbonBlueprint G) (d : G.Dart)
    (terminal side : Bool) :
    PolygonalEndpointLink.SectorRay B
      (incidentOfFlag B (bandAttachFlag B d terminal)) :=
  if side then
    ⟨bandLongAtAttachCorner B d terminal,
      rawPoint_bandLongAtAttachCorner B d terminal⟩
  else
    ⟨bandAttachFlag B d terminal, rfl⟩

/-- The rays at any rectangular band corner are exactly the short-side ray
and the matching long-side ray. -/
noncomputable def bandAttachCornerRayEquivBool
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    PolygonalEndpointLink.SectorRay B
        (incidentOfFlag B (bandAttachFlag B d terminal)) ≃ Bool := by
  classical
  refine
    { toFun := fun r =>
        if r.1 = bandAttachFlag B d terminal then false else true
      invFun := bandAttachCornerRay B d terminal
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    obtain h | h :=
      endpointFlag_eq_attach_or_longAtAttach
        B d terminal r.1 r.property
    · have hr :
          r = ⟨bandAttachFlag B d terminal, rfl⟩ :=
        Subtype.ext h
      subst r
      simp [bandAttachCornerRay]
    · have hne :
          bandLongAtAttachCorner B d terminal ≠
            bandAttachFlag B d terminal :=
        bandLongAtAttachCorner_ne B d terminal
      have hr :
          r =
            ⟨bandLongAtAttachCorner B d terminal,
              rawPoint_bandLongAtAttachCorner B d terminal⟩ :=
        Subtype.ext h
      subst r
      simp [bandAttachCornerRay, hne]
  · intro side
    cases side
    · simp [bandAttachCornerRay]
    · simp [bandAttachCornerRay,
        bandLongAtAttachCorner_ne B d terminal]

/-- Every rectangular band corner has exactly two endpoint rays. -/
theorem card_sectorRay_incident_bandAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    Fintype.card
        (PolygonalEndpointLink.SectorRay B
          (incidentOfFlag B (bandAttachFlag B d terminal))) = 2 := by
  rw [Fintype.card_congr
    (bandAttachCornerRayEquivBool B d terminal)]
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
  have hx :
      x = incidentOfFlag B p := by
    apply Subtype.ext
    exact hp.symm
  subst x
  exact hcard

/-- Every incident raw endpoint lying in a rectangular band cell has two
rays, independently of which endpoint flag originally witnessed it. -/
theorem card_sectorRay_of_eq_rawBand
    (B : RibbonBlueprint G)
    {u : EndpointVertex B}
    (x : PolygonalEndpointLink.Sector B u)
    (e : G.Edge) (z : RibbonBandGluing.BandRectangleCell B e)
    (hx : x.1 = rawBand B e z) :
    Fintype.card (PolygonalEndpointLink.SectorRay B x) = 2 := by
  have hend : x.1 ∈ Set.range (rawPoint B) := by
    simpa only [range_rawPoint B] using x.property.1
  obtain ⟨q, hq⟩ := hend
  have hband : rawPoint B q = rawBand B e z :=
    hq.trans hx
  rcases q with ⟨j, right, terminal⟩
  rcases j with d | j
  · cases right
    · have hk := congrArg (rawCellKind B) hband
      norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
        rawSquare, rawBand] at hk
    · apply card_sectorRay_of_representative B x
        (bandAttachFlag B d terminal)
      · simpa only [bandAttachFlag] using hq
      · exact card_sectorRay_incident_bandAttachFlag B d terminal
  · rcases j with j | j
    · rcases j with ⟨f, d⟩
      cases right
      · rcases d with ⟨d, hd⟩
        subst f
        have hflag :
            ((Sum.inr (Sum.inl
                ⟨B.rotationSystem.faceOf d, ⟨d, rfl⟩⟩),
              false, terminal) : EndpointFlag B) =
              bandLongFlag B d terminal := by
          simp [bandLongFlag]
        rw [hflag] at hq
        let p := bandAttachAtLongCorner B d terminal
        apply card_sectorRay_of_representative B x p
        · exact
            (rawPoint_bandAttachAtLongCorner B d terminal).trans hq
        · unfold p bandAttachAtLongCorner
          exact card_sectorRay_incident_bandAttachFlag B
            (if terminal then G.reverseDart d else d) (!terminal)
      · have hk := congrArg (rawCellKind B) hband
        norm_num [rawCellKind, rawPoint, glueSide, glueRight,
          rawCapTriangle, rawBand] at hk <;> omega
    · rcases j with j | j
      · rcases j with ⟨f, d, i⟩
        cases right
        · have hk := congrArg (rawCellKind B) hband
          norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
            rawSquare, rawBand] at hk
        · have hk := congrArg (rawCellKind B) hband
          norm_num [rawCellKind, rawPoint, glueSide, glueRight,
            rawCapTriangle, rawBand] at hk <;> omega
      · rcases j with j | j
        · rcases j with ⟨f, d⟩
          cases right
          · have hk := congrArg (rawCellKind B) hband
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              rawCapTriangle, rawBand] at hk <;> omega
          · have hk := congrArg (rawCellKind B) hband
            norm_num [rawCellKind, rawPoint, glueSide, glueRight,
              rawCapTriangle, rawBand] at hk <;> omega
        · rcases j with ⟨v, i⟩
          cases right
          · have hk := congrArg (rawCellKind B) hband
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              rawSquare, rawBand] at hk
          · have hk := congrArg (rawCellKind B) hband
            norm_num [rawCellKind, rawPoint, glueSide, glueRight,
              rawIsolatedCap, rawBand] at hk <;> omega

end PolygonalEndpointBandRays
end SdpBounds
