import SdpBounds.Proofs.PolygonalFlatChartTypes
import SdpBounds.Proofs.PolygonalEndpointSectorSupport

/-!
# Uniqueness of strict polygon-cell charts on overlaps
-/

namespace SdpBounds
namespace PolygonalCellOverlap

open PolygonalEndpointSectorSupport
open PolygonalFlatChartTypes
open PolygonalInteriorCharts
open PolygonalStrictCharts
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- Strict-interior parameter type of a cell chart. -/
abbrev CellDomain
    (B : RibbonBlueprint G) :
    CellIndex B → Type
  | Sum.inl _v => OpenUnitSquareCell
  | Sum.inr (Sum.inl e) => OpenBandRectangleCell B e
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)) =>
      OpenFaceTriangle B f d
  | Sum.inr (Sum.inr (Sum.inr _v)) =>
      OpenUnitSquareCell

/-- Canonical quotient parameterization of a strict cell. -/
noncomputable def cellMap
    (B : RibbonBlueprint G) :
    (c : CellIndex B) → CellDomain B c →
      PolygonalSurface B
  | Sum.inl v, p => openSquareMap B v p
  | Sum.inr (Sum.inl e), p => openBandMap B e p
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)), p =>
      openCapTriangleMap B f d p
  | Sum.inr (Sum.inr (Sum.inr v)), p =>
      openIsolatedCapMap B v p

/-- The literal raw representative of a strict cell parameter. -/
def cellRaw
    (B : RibbonBlueprint G) :
    (c : CellIndex B) → CellDomain B c → RawCell B
  | Sum.inl v, p => rawSquare B v p.1
  | Sum.inr (Sum.inl e), p => rawBand B e p.1
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)), p =>
      rawCapTriangle B f d p.1
  | Sum.inr (Sum.inr (Sum.inr v)), p =>
      rawIsolatedCap B v p.1

theorem quotientMap_cellRaw
    (B : RibbonBlueprint G)
    (c : CellIndex B) (p : CellDomain B c) :
    quotientMap B (cellRaw B c p) = cellMap B c p := by
  rcases c with v | c
  · rfl
  · rcases c with e | c
    · rfl
    · rcases c with fd | v <;> rfl

@[simp] theorem rawCellIndex_cellRaw
    (B : RibbonBlueprint G)
    (c : CellIndex B) (p : CellDomain B c) :
    rawCellIndex B (cellRaw B c p) = c := by
  rcases c with v | c
  · rfl
  · rcases c with e | c
    · rfl
    · rcases c with fd | v <;> rfl

theorem cellChart_source
    (B : RibbonBlueprint G) (c : CellIndex B) :
    (cellChart B c).source =
      Set.range (cellMap B c) := by
  rcases c with v | c
  · exact squareChart_source B v
  · rcases c with e | c
    · exact bandChart_source B e
    · rcases c with fd | v
      · exact capTriangleChart_source B fd.1 fd.2
      · exact isolatedCapChart_source B v

/-- A strict cell representative has no distinct representative in its
surface-equivalence class. -/
theorem raw_eq_cellRaw_of_eqvGen
    (B : RibbonBlueprint G)
    (c : CellIndex B) (p : CellDomain B c)
    {y : RawCell B}
    (h :
      Relation.EqvGen (ElementaryGlue B)
        (cellRaw B c p) y) :
    y = cellRaw B c p := by
  rcases c with v | c
  · exact
      PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
        B v p.1 p.2 h
  · rcases c with e | c
    · exact
        PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
          B e p.1 p.2 h
    · rcases c with fd | v
      · exact
          PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
            B fd.1 fd.2 p.1 p.2 h
      · exact
          PolygonalSurfaceInteriors.eq_of_eqvGen_openIsolatedCap
            B v p.1 p.2 h

/-- A strict cell point is not either endpoint of any elementary gluing
generator. -/
theorem cellRaw_not_incident
    (B : RibbonBlueprint G)
    (c : CellIndex B) (p : CellDomain B c)
    {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    x ≠ cellRaw B c p ∧ y ≠ cellRaw B c p := by
  rcases c with v | c
  · exact
      PolygonalSurfaceInteriors.elementary_not_incident_openSquare
        B v p.1 p.2 h
  · rcases c with e | c
    · exact
        PolygonalSurfaceInteriors.elementary_not_incident_openBand
          B e p.1 p.2 h
    · rcases c with fd | v
      · exact
          PolygonalSurfaceInteriors.elementary_not_incident_openCapTriangle
            B fd.1 fd.2 p.1 p.2 h
      · exact
          PolygonalSurfaceInteriors.elementary_not_incident_openIsolatedCap
            B v p.1 p.2 h

theorem cellRaw_ne_glueSide
    (B : RibbonBlueprint G)
    (c : CellIndex B) (p : CellDomain B c)
    (j : PolygonalGlueClosed.GlueIndex B)
    (t : PolygonalGlueClosed.GlueParam B j)
    (right : Bool) :
    cellRaw B c p ≠
      PolygonalGlueClosed.glueSide B j right t := by
  have hglue :
      ElementaryGlue B
        (PolygonalGlueClosed.glueLeft B j t)
        (PolygonalGlueClosed.glueRight B j t) :=
    (PolygonalGlueClosed.elementaryGlue_iff_exists_index B).2
      ⟨j, t, rfl, rfl⟩
  have hn := cellRaw_not_incident B c p hglue
  cases right
  · exact fun h =>
      hn.1 (by
        simpa [PolygonalGlueClosed.glueSide] using h.symm)
  · exact fun h =>
      hn.2 (by
        simpa [PolygonalGlueClosed.glueSide] using h.symm)

/-- Equality in the quotient between strict cell points is literal equality
of their raw representatives. -/
theorem cellRaw_eq_of_cellMap_eq
    (B : RibbonBlueprint G)
    (c k : CellIndex B)
    (p : CellDomain B c) (q : CellDomain B k)
    (h : cellMap B c p = cellMap B k q) :
    cellRaw B c p = cellRaw B k q := by
  have hquot :
      quotientMap B (cellRaw B c p) =
        quotientMap B (cellRaw B k q) := by
    rw [quotientMap_cellRaw, quotientMap_cellRaw]
    exact h
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (cellRaw B c p) (cellRaw B k q) := by
    exact Quotient.exact hquot
  rcases c with v | c
  · exact
      (PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
        B v p.1 p.2 heqv).symm
  · rcases c with e | c
    · exact
        (PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
          B e p.1 p.2 heqv).symm
    · rcases c with fd | v
      · exact
          (PolygonalSurfaceInteriors.eq_of_eqvGen_openCapTriangle
            B fd.1 fd.2 p.1 p.2 heqv).symm
      · exact
          (PolygonalSurfaceInteriors.eq_of_eqvGen_openIsolatedCap
            B v p.1 p.2 heqv).symm

theorem cellIndex_eq_of_cellRaw_eq
    (B : RibbonBlueprint G)
    (c k : CellIndex B)
    (p : CellDomain B c) (q : CellDomain B k)
    (h : cellRaw B c p = cellRaw B k q) :
    c = k := by
  have hlabel := congrArg (rawCellIndex B) h
  rcases c with v | c
  · rcases k with w | k
    · simpa [cellRaw, rawCellIndex, rawSquare] using hlabel
    · rcases k with e | k
      · simp [cellRaw, rawCellIndex, rawSquare, rawBand] at hlabel
      · rcases k with fd | w <;>
          simp [cellRaw, rawCellIndex, rawSquare, rawCapTriangle,
            rawIsolatedCap] at hlabel
  · rcases c with e | c
    · rcases k with w | k
      · simp [cellRaw, rawCellIndex, rawSquare, rawBand] at hlabel
      · rcases k with e' | k
        · simpa [cellRaw, rawCellIndex, rawBand] using hlabel
        · rcases k with fd | w <;>
            simp [cellRaw, rawCellIndex, rawBand, rawCapTriangle,
              rawIsolatedCap] at hlabel
    · rcases c with fd | v
      · rcases k with w | k
        · simp [cellRaw, rawCellIndex, rawSquare, rawCapTriangle] at hlabel
        · rcases k with e | k
          · simp [cellRaw, rawCellIndex, rawBand, rawCapTriangle] at hlabel
          · rcases k with fd' | w
            · simpa [cellRaw, rawCellIndex, rawCapTriangle] using hlabel
            · simp [cellRaw, rawCellIndex, rawCapTriangle,
                rawIsolatedCap] at hlabel
      · rcases k with w | k
        · simp [cellRaw, rawCellIndex, rawSquare, rawIsolatedCap] at hlabel
        · rcases k with e | k
          · simp [cellRaw, rawCellIndex, rawBand, rawIsolatedCap] at hlabel
          · rcases k with fd | w
            · simp [cellRaw, rawCellIndex, rawCapTriangle,
                rawIsolatedCap] at hlabel
            · simpa [cellRaw, rawCellIndex, rawIsolatedCap] using hlabel

/-- Two strict cell charts with a common source point have the same cell
index. -/
theorem cellIndex_eq_of_mem_both
    (B : RibbonBlueprint G)
    (c k : CellIndex B)
    {x : PolygonalSurface B}
    (hc : x ∈ (cellChart B c).source)
    (hk : x ∈ (cellChart B k).source) :
    c = k := by
  rw [cellChart_source] at hc hk
  obtain ⟨p, hp⟩ := hc
  obtain ⟨q, hq⟩ := hk
  apply cellIndex_eq_of_cellRaw_eq B c k p q
  apply cellRaw_eq_of_cellMap_eq B c k p q
  exact hp.trans hq.symm

end PolygonalCellOverlap
end SdpBounds
