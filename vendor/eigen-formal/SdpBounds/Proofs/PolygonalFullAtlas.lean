import SdpBounds.Proofs.FiniteComplexAtlas
import SdpBounds.Proofs.PolygonalComponentEndpointAtlas
import SdpBounds.Proofs.PolygonalEndpointPairCompatibility
import SdpBounds.Proofs.PolygonalFlatPairCompatibility

/-!
# Full-surface chart indices and restriction to components

Analytic compatibility is a local statement on the full polygonal quotient.
This file separates it from the bookkeeping needed to restrict charts to a
fixed clopen rotation-system component.
-/

open scoped ContDiff Manifold Topology

namespace SdpBounds
namespace PolygonalFullAtlas

open Multigraph
open PolygonalComponentEndpointAtlas
open PolygonalEndpointChart
open PolygonalEndpointCombinatorics
open PolygonalEndpointCellCompatibility
open PolygonalEndpointPairCompatibility
open PolygonalEndpointSeamCompatibility
open PolygonalEnergyCells
open PolygonalFlatAtlas
open PolygonalFlatPairCompatibility
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- The eight flat chart kinds, grouped as strict cells and seams. -/
abbrev FullFlatChartIndex (B : RibbonBlueprint G) :=
  PolygonalFlatChartTypes.CellIndex B ⊕
    PolygonalFlatChartTypes.SeamIndex B

/-- All full-surface flat and endpoint charts. -/
abbrev FullChartIndex (B : RibbonBlueprint G) :=
  FullFlatChartIndex B ⊕ EndpointVertex B

noncomputable instance fullChartIndexFintype
    (B : RibbonBlueprint G) :
    Fintype (FullChartIndex B) :=
  Fintype.ofFinite _

/-- The full-surface chart represented by a flat index. -/
noncomputable def fullFlatChart
    (B : RibbonBlueprint G) :
    FullFlatChartIndex B →
      OpenPartialHomeomorph
        (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ
  | Sum.inl c =>
      PolygonalFlatChartTypes.cellChart B c
  | Sum.inr s =>
      PolygonalFlatChartTypes.seamChart B s

/-- The full-surface chart represented by an arbitrary chart index. -/
noncomputable def fullChart
    (B : RibbonBlueprint G) :
    FullChartIndex B →
      OpenPartialHomeomorph
        (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ
  | Sum.inl i => fullFlatChart B i
  | Sum.inr u => endpointChart B u

/-- All charts in the full polygonal family are pairwise analytically
compatible. -/
theorem fullChart_mem
    (B : RibbonBlueprint G)
    (i j : FullChartIndex B) :
    (fullChart B i).symm.trans (fullChart B j) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  rcases i with i | u <;> rcases j with j | v
  · rcases i with c | s <;> rcases j with k | t
    · exact PolygonalFlatPairCompatibility.cell_cell_mem B c k
    · exact PolygonalCellSeamOverlap.cell_to_seam_mem B c t
    · exact PolygonalCellSeamOverlap.seam_to_cell_mem B s k
    · exact PolygonalFlatPairCompatibility.seam_seam_mem B s t
  · rcases i with c | s
    · exact cell_to_endpoint_mem B c v
    · exact seam_to_endpoint_mem B s v
  · rcases j with c | s
    · exact endpoint_to_cell_mem B u c
    · exact endpoint_to_seam_mem B u s
  · exact endpoint_endpoint_mem B u v

/-- Forget the component proofs in a component flat-chart index. -/
def forgetFlatIndex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    FlatChartIndex B c → FullFlatChartIndex B
  | Sum.inl v => Sum.inl (Sum.inl v.1)
  | Sum.inr (Sum.inl e) =>
      Sum.inl (Sum.inr (Sum.inl e.1))
  | Sum.inr (Sum.inr (Sum.inl fd)) =>
      Sum.inl (Sum.inr (Sum.inr (Sum.inl fd)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl v))) =>
      Sum.inl (Sum.inr (Sum.inr (Sum.inr v)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))) =>
      Sum.inr (Sum.inl d)
  | Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl fd))))) =>
      Sum.inr (Sum.inr (Sum.inl fd))
  | Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl fdi)))))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl fdi)))
  | Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr fd)))))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr fd)))

/-- Forget the component proofs in a component chart index. -/
def forgetIndex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    ChartIndex B c → FullChartIndex B
  | Sum.inl i => Sum.inl (forgetFlatIndex B c i)
  | Sum.inr u => Sum.inr u.1

theorem flatChart_eq_subtypeRestr
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : FlatChartIndex B c) :
    flatChart B c i =
      (fullFlatChart B (forgetFlatIndex B c i)).subtypeRestr
        (PolygonalComponentStrictCharts.componentOpenNonempty B c) := by
  rcases i with v | e
  · rfl
  · rcases e with e | i
    · rfl
    · rcases i with fd | i
      · rfl
      · rcases i with v | i
        · rfl
        · rcases i with d | i
          · rfl
          · rcases i with fd | i
            · rfl
            · rcases i with fdi | fd <;> rfl

theorem chart_eq_subtypeRestr
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : ChartIndex B c) :
    chart B c i =
      (fullChart B (forgetIndex B c i)).subtypeRestr
        (PolygonalComponentStrictCharts.componentOpenNonempty B c) := by
  rcases i with i | u
  · exact flatChart_eq_subtypeRestr B c i
  · rfl

/-- Compatibility of full-surface charts descends automatically to every
clopen component restriction.  The conclusion is stated in exactly the
form consumed by `FiniteComplexAtlas.Data`. -/
theorem component_compatible_of_full
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hfull :
      ∀ i j : FullChartIndex B,
        (fullChart B i).symm.trans (fullChart B j) ∈
          contDiffGroupoid ω 𝓘(ℂ))
    (i j : ChartIndex B c) :
    ContDiffOn ℂ ω
      (𝓘(ℂ) ∘
        ((chart B c i).symm.trans (chart B c j)) ∘
          𝓘(ℂ).symm)
      (𝓘(ℂ).symm ⁻¹'
          ((chart B c i).symm.trans (chart B c j)).source ∩
        Set.range 𝓘(ℂ)) := by
  rw [chart_eq_subtypeRestr B c i,
    chart_eq_subtypeRestr B c j]
  have hmem :
      ((fullChart B (forgetIndex B c i)).subtypeRestr
          (PolygonalComponentStrictCharts.componentOpenNonempty B c)).symm.trans
        ((fullChart B (forgetIndex B c j)).subtypeRestr
          (PolygonalComponentStrictCharts.componentOpenNonempty B c)) ∈
        contDiffGroupoid ω 𝓘(ℂ) := by
    apply (contDiffGroupoid ω 𝓘(ℂ)).mem_of_eqOnSource
      (closedUnderRestriction'
        (hfull (forgetIndex B c i) (forgetIndex B c j))
        ((fullChart B (forgetIndex B c i)).isOpen_inter_preimage_symm
          (PolygonalComponentStrictCharts.componentOpen B c).2))
    exact
      (fullChart B (forgetIndex B c i)).subtypeRestr_symm_trans_subtypeRestr
        (PolygonalComponentStrictCharts.componentOpenNonempty B c)
        (fullChart B (forgetIndex B c j))
  exact (mem_groupoid_of_pregroupoid.mp hmem).1

end PolygonalFullAtlas
end SdpBounds
