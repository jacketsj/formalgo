import SdpBounds.Proofs.PolygonalCellOverlap

/-!
# Compatibility of strict cell and seam charts

Every common point of a strict cell chart and a seam chart lies on one
of the two strict halves of that seam.  Raw-cell rigidity identifies which
half without any geometric assumption.
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace PolygonalCellSeamOverlap

open AtlasLocalMediation
open PolygonalCellOverlap
open PolygonalEndpointSectorSupport
open PolygonalFlatChartTypes
open PolygonalSurfaceQuotient

variable {G : Multigraph}

@[simp] theorem rawCellIndex_seamPositiveRaw
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s) :
    rawCellIndex B (seamPositiveRaw B s p) =
      positiveCell B s := by
  rcases s with d | s
  · rfl
  · rcases s with fd | s
    · rfl
    · rcases s with fdi | fd <;> rfl

@[simp] theorem rawCellIndex_seamNegativeRaw
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s) :
    rawCellIndex B (seamNegativeRaw B s p) =
      negativeCell B s := by
  rcases s with d | s
  · rfl
  · rcases s with fd | s
    · rfl
    · rcases s with fdi | fd <;> rfl

theorem cell_eq_positive_of_map_eq
    (B : RibbonBlueprint G)
    (c : CellIndex B) (s : SeamIndex B)
    (p : CellDomain B c) (q : SeamDomain B s)
    (h : cellMap B c p = seamMap B s q)
    (hq : 0 ≤ seamDepth B s q) :
    c = positiveCell B s := by
  have hquot :
      quotientMap B (cellRaw B c p) =
        quotientMap B (seamPositiveRaw B s q) := by
    rw [quotientMap_cellRaw, ← seamMap_eq_positive B s q hq]
    exact h
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (cellRaw B c p) (seamPositiveRaw B s q) :=
    Quotient.exact hquot
  have hraw :
      seamPositiveRaw B s q = cellRaw B c p :=
    raw_eq_cellRaw_of_eqvGen B c p heqv
  have hlabel := congrArg (rawCellIndex B) hraw
  simpa using hlabel.symm

theorem cell_eq_negative_of_map_eq
    (B : RibbonBlueprint G)
    (c : CellIndex B) (s : SeamIndex B)
    (p : CellDomain B c) (q : SeamDomain B s)
    (h : cellMap B c p = seamMap B s q)
    (hq : ¬ 0 ≤ seamDepth B s q) :
    c = negativeCell B s := by
  have hquot :
      quotientMap B (cellRaw B c p) =
        quotientMap B (seamNegativeRaw B s q) := by
    rw [quotientMap_cellRaw, ← seamMap_eq_negative B s q hq]
    exact h
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (cellRaw B c p) (seamNegativeRaw B s q) :=
    Quotient.exact hquot
  have hraw :
      seamNegativeRaw B s q = cellRaw B c p :=
    raw_eq_cellRaw_of_eqvGen B c p heqv
  have hlabel := congrArg (rawCellIndex B) hraw
  simpa using hlabel.symm

/-- A strict cell and a seam with a common point are one of the seam's
two adjacent cells. -/
theorem cell_eq_positive_or_negative_of_mem
    (B : RibbonBlueprint G)
    (c : CellIndex B) (s : SeamIndex B)
    {x : PolygonalSurface B}
    (hc : x ∈ (cellChart B c).source)
    (hs : x ∈ (seamChart B s).source) :
    c = positiveCell B s ∨ c = negativeCell B s := by
  rw [cellChart_source] at hc
  rw [seamChart_source] at hs
  obtain ⟨p, hp⟩ := hc
  obtain ⟨q, hq⟩ := hs
  have hmap : cellMap B c p = seamMap B s q :=
    hp.trans hq.symm
  by_cases hd : 0 ≤ seamDepth B s q
  · exact Or.inl
      (cell_eq_positive_of_map_eq B c s p q hmap hd)
  · exact Or.inr
      (cell_eq_negative_of_map_eq B c s p q hmap hd)

/-- Every strict-cell-to-seam transition is complex analytic. -/
theorem cell_to_seam_mem
    (B : RibbonBlueprint G)
    (c : CellIndex B) (s : SeamIndex B) :
    (cellChart B c).symm.trans (seamChart B s) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply mem_of_locally_via
  intro z hz
  have hz' :
      z ∈ (cellChart B c).target ∧
        (cellChart B c).symm z ∈
          (seamChart B s).source := by
    simpa only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
      Set.mem_preimage] using hz
  let x := (cellChart B c).symm z
  have hxc : x ∈ (cellChart B c).source :=
    (cellChart B c).map_target hz'.1
  have hxs : x ∈ (seamChart B s).source := hz'.2
  rcases cell_eq_positive_or_negative_of_mem
      B c s hxc hxs with hpos | hneg
  · subst c
    refine
      ⟨cellChart B (positiveCell B s), hxc,
        symm_trans_mem_contDiffGroupoid _, ?_⟩
    exact seam_to_positive_mem B s
  · subst c
    refine
      ⟨cellChart B (negativeCell B s), hxc,
        symm_trans_mem_contDiffGroupoid _, ?_⟩
    exact seam_to_negative_mem B s

/-- Every seam-to-strict-cell transition is complex analytic. -/
theorem seam_to_cell_mem
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (c : CellIndex B) :
    (seamChart B s).symm.trans (cellChart B c) ∈
      contDiffGroupoid ω 𝓘(ℂ) :=
  (contDiffGroupoid ω 𝓘(ℂ)).symm
    (cell_to_seam_mem B c s)

end PolygonalCellSeamOverlap
end SdpBounds
