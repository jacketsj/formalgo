import SdpBounds.Proofs.PolygonalEndpointBandRays

/-!
# Endpoint rays of isolated-vertex square caps

For an isolated graph vertex the polygonal surface uses two unit squares
whose four sides are paired with reversed boundary orientation.  At every
corner of either square, precisely the two consecutive side flags occur.
-/

namespace SdpBounds
namespace PolygonalEndpointIsolatedRays

open Multigraph
open PolygonalSurfaceQuotient
open PolygonalGlueClosed
open PolygonalEndpointCombinatorics
open RibbonCellComplex

variable {G : Multigraph}

private def rawCellKind (B : RibbonBlueprint G) :
    RawCell B → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

private def rawSquareVertex (B : RibbonBlueprint G) :
    RawCell B → Option G.Vertex
  | Sum.inl x => some x.1
  | _ => none

/-- Counterclockwise successor of a unit-square side. -/
def nextSquareSide (i : Fin 4) : Fin 4 :=
  if i = 0 then 1
  else if i = 1 then 2
  else if i = 2 then 3
  else 0

/-- Counterclockwise predecessor of a unit-square side. -/
def previousSquareSide (i : Fin 4) : Fin 4 :=
  if i = 0 then 3
  else if i = 1 then 0
  else if i = 2 then 1
  else 2

/-- One side-endpoint occurrence in the isolated-square gluing. -/
def isolatedFlag
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (right : Bool) (i : Fin 4) (terminal : Bool) :
    EndpointFlag B :=
  (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))),
    right, terminal)

@[simp]
theorem rawPoint_isolatedCapFlag
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool) :
    rawPoint B (isolatedFlag B v true i terminal) =
      rawIsolatedCap B v
        (oppositeSquareSide i
          (glueEndpointParam B
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))))
            terminal)) :=
  rfl

@[simp]
theorem rawPoint_isolatedSquareFlag
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool) :
    rawPoint B (isolatedFlag B v false i terminal) =
      rawSquare B v
        (squareSide i
          (glueEndpointParam B
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))))
            terminal)) :=
  rfl

/-- The other consecutive side occurrence at the same square corner. -/
def otherIsolatedFlag
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (right : Bool) (i : Fin 4) (terminal : Bool) :
    EndpointFlag B :=
  if terminal then
    isolatedFlag B v right (nextSquareSide i) false
  else
    isolatedFlag B v right (previousSquareSide i) true

/-- Consecutive side occurrences meet at the same raw corner, on both the
vertex square and its oppositely oriented cap square. -/
theorem rawPoint_otherIsolatedFlag
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (right : Bool) (i : Fin 4) (terminal : Bool) :
    rawPoint B (otherIsolatedFlag B v right i terminal) =
      rawPoint B (isolatedFlag B v right i terminal) := by
  fin_cases i <;> cases right <;> cases terminal <;>
    simp [otherIsolatedFlag, isolatedFlag,
      nextSquareSide, previousSquareSide,
      rawPoint, glueSide, glueLeft, glueRight,
      glueEndpointParam, glueLength,
      squareSide, squareSidePoint, oppositeSquareSide,
      rawSquare, rawIsolatedCap, Fin.ext_iff]

theorem otherIsolatedFlag_ne
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (right : Bool) (i : Fin 4) (terminal : Bool) :
    otherIsolatedFlag B v right i terminal ≠
      isolatedFlag B v right i terminal := by
  intro h
  fin_cases i <;> cases terminal <;>
    simp [otherIsolatedFlag, isolatedFlag,
      nextSquareSide, previousSquareSide, Fin.ext_iff] at h

private theorem isolatedFlag_eq_of_rawPoint_eq
    (B : RibbonBlueprint G)
    (v w : IsolatedVertex G) (right : Bool)
    (i j : Fin 4) (terminal otherTerminal : Bool)
    (h :
      rawPoint B (isolatedFlag B w right j otherTerminal) =
        rawPoint B (isolatedFlag B v right i terminal)) :
    isolatedFlag B w right j otherTerminal =
        isolatedFlag B v right i terminal ∨
      isolatedFlag B w right j otherTerminal =
        otherIsolatedFlag B v right i terminal := by
  rcases v with ⟨v, hv⟩
  rcases w with ⟨w, hw⟩
  fin_cases i <;> fin_cases j <;>
    cases right <;> cases terminal <;> cases otherTerminal <;>
    simp [rawPoint, isolatedFlag, otherIsolatedFlag,
      nextSquareSide, previousSquareSide,
      glueSide, glueLeft, glueRight,
      glueEndpointParam, glueLength,
      squareSide, squareSidePoint, oppositeSquareSide,
      rawSquare, rawIsolatedCap, Fin.ext_iff] at h ⊢
  all_goals
    aesop

/-- On the cap square, no other gluing family can represent the raw
corner, so the preceding coordinate calculation is exhaustive. -/
theorem endpointFlag_eq_isolatedCap_or_other
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (isolatedFlag B v true i terminal)) :
    q = isolatedFlag B v true i terminal ∨
      q = otherIsolatedFlag B v true i terminal := by
  rw [rawPoint_isolatedCapFlag] at hq
  rcases q with ⟨j, right, otherTerminal⟩
  rcases j with d | j
  · have hk := congrArg (rawCellKind B) hq
    cases right <;>
      norm_num [rawCellKind, rawPoint, isolatedFlag,
        glueSide, glueLeft, glueRight,
        rawSquare, rawBand, rawIsolatedCap,
        rawPoint_isolatedCapFlag] at hk <;> omega
  · rcases j with j | j
    · rcases j with ⟨f, d⟩
      have hk := congrArg (rawCellKind B) hq
      cases right <;>
        norm_num [rawCellKind, rawPoint, isolatedFlag,
          glueSide, glueLeft, glueRight,
          rawBand, rawCapTriangle, rawIsolatedCap,
          rawPoint_isolatedCapFlag] at hk <;> omega
    · rcases j with j | j
      · rcases j with ⟨f, d, k⟩
        have hk := congrArg (rawCellKind B) hq
        cases right <;>
          norm_num [rawCellKind, rawPoint, isolatedFlag,
            glueSide, glueLeft, glueRight,
            rawSquare, rawCapTriangle, rawIsolatedCap,
            rawPoint_isolatedCapFlag] at hk <;> omega
      · rcases j with j | j
        · rcases j with ⟨f, d⟩
          have hk := congrArg (rawCellKind B) hq
          cases right <;>
            norm_num [rawCellKind, rawPoint, isolatedFlag,
              glueSide, glueLeft, glueRight,
              rawCapTriangle, rawIsolatedCap,
              rawPoint_isolatedCapFlag] at hk <;> omega
        · rcases j with ⟨w, j⟩
          cases right
          · have hk := congrArg (rawCellKind B) hq
            norm_num [rawCellKind, rawPoint, isolatedFlag,
              glueSide, glueLeft, rawSquare, rawIsolatedCap,
              rawPoint_isolatedCapFlag] at hk <;> omega
          · exact isolatedFlag_eq_of_rawPoint_eq
              B v w true i j terminal otherTerminal hq

/-- On an isolated vertex square, other square-valued gluing families
would supply a dart incident with the isolated vertex and are therefore
impossible.  Hence only the two consecutive isolated-side flags remain. -/
theorem endpointFlag_eq_isolatedSquare_or_other
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool)
    (q : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (isolatedFlag B v false i terminal)) :
    q = isolatedFlag B v false i terminal ∨
      q = otherIsolatedFlag B v false i terminal := by
  rw [rawPoint_isolatedSquareFlag] at hq
  rcases q with ⟨j, right, otherTerminal⟩
  rcases j with d | j
  · cases right
    · have hvtx := congrArg (rawSquareVertex B) hq
      simp [rawSquareVertex, rawPoint, glueSide, glueLeft,
        rawSquare] at hvtx
      exact False.elim (v.property d hvtx)
    · have hk := congrArg (rawCellKind B) hq
      norm_num [rawCellKind, rawPoint, glueSide, glueRight,
        rawSquare, rawBand] at hk
  · rcases j with j | j
    · rcases j with ⟨f, d⟩
      have hk := congrArg (rawCellKind B) hq
      cases right <;>
        norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
          glueRight, rawSquare, rawBand, rawCapTriangle] at hk <;> omega
    · rcases j with j | j
      · rcases j with ⟨f, d, k⟩
        cases right
        · have hvtx := congrArg (rawSquareVertex B) hq
          simp [rawSquareVertex, rawPoint, glueSide, glueLeft,
            rawSquare] at hvtx
          exact False.elim
            (v.property
              (FaceCycles.facePerm B.rotationSystem d) hvtx)
        · have hk := congrArg (rawCellKind B) hq
          norm_num [rawCellKind, rawPoint, glueSide, glueRight,
            rawSquare, rawCapTriangle] at hk <;> omega
      · rcases j with j | j
        · rcases j with ⟨f, d⟩
          have hk := congrArg (rawCellKind B) hq
          cases right <;>
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              glueRight, rawSquare, rawCapTriangle] at hk <;> omega
        · rcases j with ⟨w, j⟩
          cases right
          · exact isolatedFlag_eq_of_rawPoint_eq
              B v w false i j terminal otherTerminal hq
          · have hk := congrArg (rawCellKind B) hq
            norm_num [rawCellKind, rawPoint, glueSide, glueRight,
              rawSquare, rawIsolatedCap] at hk <;> omega

/-- The two explicit cap-square flags, bundled as rays. -/
noncomputable def isolatedCapCornerRay
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal side : Bool) :
    PolygonalEndpointLink.SectorRay B
      (incidentOfFlag B (isolatedFlag B v true i terminal)) :=
  if side then
    ⟨otherIsolatedFlag B v true i terminal,
      rawPoint_otherIsolatedFlag B v true i terminal⟩
  else
    ⟨isolatedFlag B v true i terminal, rfl⟩

/-- The rays at an isolated cap-square corner are equivalent to `Bool`. -/
noncomputable def isolatedCapCornerRayEquivBool
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool) :
    PolygonalEndpointLink.SectorRay B
        (incidentOfFlag B (isolatedFlag B v true i terminal)) ≃ Bool := by
  classical
  refine
    { toFun := fun r =>
        if r.1 = isolatedFlag B v true i terminal then false else true
      invFun := isolatedCapCornerRay B v i terminal
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    obtain h | h :=
      endpointFlag_eq_isolatedCap_or_other
        B v i terminal r.1 r.property
    · have hr :
          r = ⟨isolatedFlag B v true i terminal, rfl⟩ :=
        Subtype.ext h
      subst r
      simp [isolatedCapCornerRay]
    · have hne :=
        otherIsolatedFlag_ne B v true i terminal
      have hr :
          r = ⟨otherIsolatedFlag B v true i terminal,
            rawPoint_otherIsolatedFlag B v true i terminal⟩ :=
        Subtype.ext h
      subst r
      simp [isolatedCapCornerRay, hne]
  · intro side
    cases side
    · simp [isolatedCapCornerRay]
    · simp [isolatedCapCornerRay,
        otherIsolatedFlag_ne B v true i terminal]

theorem card_sectorRay_incident_isolatedCapFlag
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool) :
    Fintype.card
        (PolygonalEndpointLink.SectorRay B
          (incidentOfFlag B (isolatedFlag B v true i terminal))) = 2 := by
  rw [Fintype.card_congr
    (isolatedCapCornerRayEquivBool B v i terminal)]
  decide

/-- The two explicit vertex-square flags, bundled as rays. -/
noncomputable def isolatedSquareCornerRay
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal side : Bool) :
    PolygonalEndpointLink.SectorRay B
      (incidentOfFlag B (isolatedFlag B v false i terminal)) :=
  if side then
    ⟨otherIsolatedFlag B v false i terminal,
      rawPoint_otherIsolatedFlag B v false i terminal⟩
  else
    ⟨isolatedFlag B v false i terminal, rfl⟩

/-- The rays at an isolated vertex-square corner are equivalent to
`Bool`. -/
noncomputable def isolatedSquareCornerRayEquivBool
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool) :
    PolygonalEndpointLink.SectorRay B
        (incidentOfFlag B (isolatedFlag B v false i terminal)) ≃ Bool := by
  classical
  refine
    { toFun := fun r =>
        if r.1 = isolatedFlag B v false i terminal then false else true
      invFun := isolatedSquareCornerRay B v i terminal
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    obtain h | h :=
      endpointFlag_eq_isolatedSquare_or_other
        B v i terminal r.1 r.property
    · have hr :
          r = ⟨isolatedFlag B v false i terminal, rfl⟩ :=
        Subtype.ext h
      subst r
      simp [isolatedSquareCornerRay]
    · have hne :=
        otherIsolatedFlag_ne B v false i terminal
      have hr :
          r = ⟨otherIsolatedFlag B v false i terminal,
            rawPoint_otherIsolatedFlag B v false i terminal⟩ :=
        Subtype.ext h
      subst r
      simp [isolatedSquareCornerRay, hne]
  · intro side
    cases side
    · simp [isolatedSquareCornerRay]
    · simp [isolatedSquareCornerRay,
        otherIsolatedFlag_ne B v false i terminal]

theorem card_sectorRay_incident_isolatedSquareFlag
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (terminal : Bool) :
    Fintype.card
        (PolygonalEndpointLink.SectorRay B
          (incidentOfFlag B
            (isolatedFlag B v false i terminal))) = 2 := by
  rw [Fintype.card_congr
    (isolatedSquareCornerRayEquivBool B v i terminal)]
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

/-- Every incident raw endpoint in an isolated cap square has exactly two
rays. -/
theorem card_sectorRay_of_eq_rawIsolatedCap
    (B : RibbonBlueprint G)
    {u : EndpointVertex B}
    (x : PolygonalEndpointLink.Sector B u)
    (v : IsolatedVertex G)
    (z : RibbonBandGluing.UnitSquareCell)
    (hx : x.1 = rawIsolatedCap B v z) :
    Fintype.card (PolygonalEndpointLink.SectorRay B x) = 2 := by
  have hend : x.1 ∈ Set.range (rawPoint B) := by
    simpa only [range_rawPoint B] using x.property.1
  obtain ⟨q, hq⟩ := hend
  have hcap : rawPoint B q = rawIsolatedCap B v z :=
    hq.trans hx
  rcases q with ⟨j, right, terminal⟩
  rcases j with d | j
  · have hk := congrArg (rawCellKind B) hcap
    cases right <;>
      norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
        glueRight, rawSquare, rawBand, rawIsolatedCap] at hk <;> omega
  · rcases j with j | j
    · rcases j with ⟨f, d⟩
      have hk := congrArg (rawCellKind B) hcap
      cases right <;>
        norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
          glueRight, rawBand, rawCapTriangle,
          rawIsolatedCap] at hk <;> omega
    · rcases j with j | j
      · rcases j with ⟨f, d, i⟩
        have hk := congrArg (rawCellKind B) hcap
        cases right <;>
          norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
            glueRight, rawSquare, rawCapTriangle,
            rawIsolatedCap] at hk <;> omega
      · rcases j with j | j
        · rcases j with ⟨f, d⟩
          have hk := congrArg (rawCellKind B) hcap
          cases right <;>
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              glueRight, rawCapTriangle,
              rawIsolatedCap] at hk <;> omega
        · rcases j with ⟨w, i⟩
          cases right
          · have hk := congrArg (rawCellKind B) hcap
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              rawSquare, rawIsolatedCap] at hk <;> omega
          · apply card_sectorRay_of_representative B x
              (isolatedFlag B w true i terminal)
            · simpa only [isolatedFlag] using hq
            · exact
                card_sectorRay_incident_isolatedCapFlag
                  B w i terminal

/-- Every incident raw endpoint in an isolated vertex square has exactly
two rays. -/
theorem card_sectorRay_of_eq_rawIsolatedSquare
    (B : RibbonBlueprint G)
    {u : EndpointVertex B}
    (x : PolygonalEndpointLink.Sector B u)
    (v : IsolatedVertex G)
    (z : RibbonBandGluing.UnitSquareCell)
    (hx : x.1 = rawSquare B v z) :
    Fintype.card (PolygonalEndpointLink.SectorRay B x) = 2 := by
  have hend : x.1 ∈ Set.range (rawPoint B) := by
    simpa only [range_rawPoint B] using x.property.1
  obtain ⟨q, hq⟩ := hend
  have hsquare : rawPoint B q = rawSquare B v z :=
    hq.trans hx
  rcases q with ⟨j, right, terminal⟩
  rcases j with d | j
  · cases right
    · have hvtx := congrArg (rawSquareVertex B) hsquare
      simp [rawSquareVertex, rawPoint, glueSide, glueLeft,
        rawSquare] at hvtx
      exact False.elim (v.property d hvtx)
    · have hk := congrArg (rawCellKind B) hsquare
      norm_num [rawCellKind, rawPoint, glueSide, glueRight,
        rawSquare, rawBand] at hk
  · rcases j with j | j
    · rcases j with ⟨f, d⟩
      have hk := congrArg (rawCellKind B) hsquare
      cases right <;>
        norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
          glueRight, rawSquare, rawBand, rawCapTriangle] at hk <;>
        omega
    · rcases j with j | j
      · rcases j with ⟨f, d, i⟩
        cases right
        · have hvtx := congrArg (rawSquareVertex B) hsquare
          simp [rawSquareVertex, rawPoint, glueSide, glueLeft,
            rawSquare] at hvtx
          exact False.elim
            (v.property
              (FaceCycles.facePerm B.rotationSystem d) hvtx)
        · have hk := congrArg (rawCellKind B) hsquare
          norm_num [rawCellKind, rawPoint, glueSide, glueRight,
            rawSquare, rawCapTriangle] at hk
          omega
      · rcases j with j | j
        · rcases j with ⟨f, d⟩
          have hk := congrArg (rawCellKind B) hsquare
          cases right <;>
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              glueRight, rawSquare, rawCapTriangle] at hk <;>
            omega
        · rcases j with ⟨w, i⟩
          cases right
          · apply card_sectorRay_of_representative B x
                (isolatedFlag B w false i terminal)
            · simpa only [isolatedFlag] using hq
            · exact
                card_sectorRay_incident_isolatedSquareFlag
                  B w i terminal
          · have hk := congrArg (rawCellKind B) hsquare
            norm_num [rawCellKind, rawPoint, glueSide, glueRight,
              rawSquare, rawIsolatedCap] at hk
            omega

end PolygonalEndpointIsolatedRays
end SdpBounds
