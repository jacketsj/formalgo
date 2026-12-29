import SdpBounds.Proofs.PolygonalSeamCentral

/-!
# Pairwise compatibility of all non-endpoint polygonal charts
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace PolygonalFlatPairCompatibility

open AtlasLocalMediation
open PolygonalCellOverlap
open PolygonalCellSeamOverlap
open PolygonalFlatChartTypes
open PolygonalSeamCellMembership
open PolygonalSeamCentral
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- Every transition between two strict cell charts is analytic. -/
theorem cell_cell_mem
    (B : RibbonBlueprint G)
    (c k : CellIndex B) :
    (cellChart B c).symm.trans (cellChart B k) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply mem_of_locally_via
  intro z hz
  have hz' :
      z ∈ (cellChart B c).target ∧
        (cellChart B c).symm z ∈
          (cellChart B k).source := by
    simpa only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
      Set.mem_preimage] using hz
  let x := (cellChart B c).symm z
  have hxc : x ∈ (cellChart B c).source :=
    (cellChart B c).map_target hz'.1
  have hxk : x ∈ (cellChart B k).source := hz'.2
  have hck := cellIndex_eq_of_mem_both B c k hxc hxk
  subst k
  exact
    ⟨cellChart B c, hxc,
      symm_trans_mem_contDiffGroupoid _,
      symm_trans_mem_contDiffGroupoid _⟩

/-- Every transition between two non-endpoint seam charts is analytic. -/
theorem seam_seam_mem
    (B : RibbonBlueprint G)
    (s k : SeamIndex B) :
    (seamChart B s).symm.trans (seamChart B k) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply mem_of_locally_via
  intro z hz
  have hz' :
      z ∈ (seamChart B s).target ∧
        (seamChart B s).symm z ∈
          (seamChart B k).source := by
    simpa only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
      Set.mem_preimage] using hz
  let x := (seamChart B s).symm z
  have hxs : x ∈ (seamChart B s).source :=
    (seamChart B s).map_target hz'.1
  have hxk : x ∈ (seamChart B k).source := hz'.2
  rw [seamChart_source] at hxs hxk
  obtain ⟨p, hp⟩ := hxs
  obtain ⟨q, hq⟩ := hxk
  have hmap : seamMap B s p = seamMap B k q :=
    hp.trans hq.symm
  by_cases hsp : 0 < seamDepth B s p
  · let c := positiveCell B s
    have hxc :
        x ∈ (cellChart B c).source := by
      rw [← hp]
      exact mem_positiveCell_of_pos B s p hsp
    exact
      ⟨cellChart B c, hxc,
        seam_to_cell_mem B s c,
        seam_to_cell_mem B k c⟩
  · by_cases hsn : seamDepth B s p < 0
    · let c := negativeCell B s
      have hxc :
          x ∈ (cellChart B c).source := by
        rw [← hp]
        exact mem_negativeCell_of_neg B s p hsn
      exact
        ⟨cellChart B c, hxc,
          seam_to_cell_mem B s c,
          seam_to_cell_mem B k c⟩
    · have hs0 : seamDepth B s p = 0 := by
        linarith
      by_cases hkp : 0 < seamDepth B k q
      · let c := positiveCell B k
        have hxc :
            x ∈ (cellChart B c).source := by
          rw [← hq]
          exact mem_positiveCell_of_pos B k q hkp
        exact
          ⟨cellChart B c, hxc,
            seam_to_cell_mem B s c,
            seam_to_cell_mem B k c⟩
      · by_cases hkn : seamDepth B k q < 0
        · let c := negativeCell B k
          have hxc :
              x ∈ (cellChart B c).source := by
            rw [← hq]
            exact mem_negativeCell_of_neg B k q hkn
          exact
            ⟨cellChart B c, hxc,
              seam_to_cell_mem B s c,
              seam_to_cell_mem B k c⟩
        · have hk0 : seamDepth B k q = 0 := by
            linarith
          have hsk :=
            seamIndex_eq_of_map_eq_of_depth_zero
              B s k p q hs0 hk0 hmap
          subst k
          exact
            ⟨seamChart B s, by
                rw [seamChart_source]
                exact ⟨p, hp⟩,
              symm_trans_mem_contDiffGroupoid _,
              symm_trans_mem_contDiffGroupoid _⟩

/-- Pairwise compatibility for the disjoint union of all strict-cell and
non-endpoint seam charts. -/
theorem flat_mem
    (B : RibbonBlueprint G)
    (i j : CellIndex B ⊕ SeamIndex B) :
    (Sum.elim (cellChart B) (seamChart B) i).symm.trans
        (Sum.elim (cellChart B) (seamChart B) j) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  rcases i with c | s <;> rcases j with k | t
  · exact cell_cell_mem B c k
  · exact cell_to_seam_mem B c t
  · exact seam_to_cell_mem B s k
  · exact seam_seam_mem B s t

end PolygonalFlatPairCompatibility
end SdpBounds
