import SdpBounds.Proofs.ComponentSphereCentering
import SdpBounds.Proofs.PolygonalBoundaryCoverage
import SdpBounds.Proofs.PolygonalComponentStrictCharts

/-!
# Flat-chart coverage of a dominant polygonal component

This file passes the literal raw-cell boundary classification to a fixed
rotation-system component.  It also removes the isolated-vertex alternative
for a component containing more than half of all graph vertices.  Thus only
the finite quotient image of polygon vertices remains to be supplied with
cone charts.
-/

namespace SdpBounds
namespace PolygonalComponentFlatCover

open Multigraph
open PolygonalSurfaceQuotient
open PolygonalSurfaceComponents
open PolygonalEnergyCells

variable {G : Multigraph}

/-- The finite image in the quotient of every raw polygon vertex and every
additional exceptional collision point used in the closed-relation proof. -/
noncomputable def exceptionalQuotientSet
    (B : RibbonBlueprint G) :
    Set (PolygonalSurface B) :=
  quotientMap B '' PolygonalGlueBounded.glueExceptionalSet B

theorem exceptionalQuotientSet_finite
    (B : RibbonBlueprint G) :
    (exceptionalQuotientSet B).Finite :=
  (PolygonalGlueBounded.glueExceptionalSet_finite B).image
    (quotientMap B)

/-- Saturating the raw endpoint set adds no new point after passage to the
quotient: every added partner is identified with the endpoint which caused
its addition. -/
theorem exceptionalQuotientSet_eq_endpoint_image
    (B : RibbonBlueprint G) :
    exceptionalQuotientSet B =
      quotientMap B '' PolygonalGlueClosed.glueEndpointSet B := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    rcases hx with hxEndpoint | hxPartner
    · exact ⟨x, hxEndpoint, rfl⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxPartner
      obtain ⟨right, hright⟩ := Set.mem_iUnion.mp hj
      obtain ⟨t, htEndpoint, rfl⟩ := hright
      refine ⟨PolygonalGlueClosed.glueSide B j right t,
        htEndpoint, ?_⟩
      exact
        PolygonalGlueClosed.quotientMap_glueSide_eq
          B j t right (!right)
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨x, Or.inl hx, rfl⟩

/-- Every exceptional quotient point has a literal endpoint occurrence. -/
theorem exists_endpoint_rep_of_mem_exceptionalQuotientSet
    (B : RibbonBlueprint G) {z : PolygonalSurface B}
    (hz : z ∈ exceptionalQuotientSet B) :
    ∃ (j : PolygonalGlueClosed.GlueIndex B)
      (right terminal : Bool),
      z = quotientMap B
        (PolygonalGlueClosed.glueSide B j right
          (PolygonalGlueClosed.glueEndpointParam B j terminal)) := by
  rw [exceptionalQuotientSet_eq_endpoint_image] at hz
  obtain ⟨x, ⟨⟨j, right, terminal⟩, hx⟩, rfl⟩ := hz
  exact ⟨j, right, terminal, congrArg (quotientMap B) hx.symm⟩

/-- The eight explicitly constructed kinds of flat chart, restricted to a
fixed component. -/
def ComponentFlatChartCover
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (z : ComponentSurface B c) : Prop :=
  (∃ v : ComponentVertex B c,
      z ∈ (PolygonalComponentStrictCharts.squareChart B c v).source) ∨
  (∃ e : ComponentEdge B c,
      z ∈ (PolygonalComponentStrictCharts.bandChart B c e).source) ∨
  (∃ (f : B.rotationSystem.Face)
      (d : RibbonCellComplex.FaceDart B.rotationSystem f),
      z ∈
        (PolygonalComponentStrictCharts.capTriangleChart B c f d).source) ∨
  (∃ v : RibbonCellComplex.IsolatedVertex G,
      z ∈
        (PolygonalComponentStrictCharts.isolatedCapChart B c v).source) ∨
  (∃ d : G.Dart,
      z ∈
        (PolygonalComponentStrictCharts.squareBandSeamChart B c d).source) ∨
  (∃ (f : B.rotationSystem.Face)
      (d : RibbonCellComplex.FaceDart B.rotationSystem f),
      z ∈
        (PolygonalComponentStrictCharts.bandCapSeamChart B c f d).source) ∨
  (∃ (f : B.rotationSystem.Face)
      (d : RibbonCellComplex.FaceDart B.rotationSystem f)
      (i : PolygonalGlueClosed.PositiveSquareSegment B f d),
      z ∈
        (PolygonalComponentStrictCharts.squareCapSeamChart B c f d i).source) ∨
  ∃ (f : B.rotationSystem.Face)
      (d : RibbonCellComplex.FaceDart B.rotationSystem f),
      z ∈
        (PolygonalComponentStrictCharts.capSeamChart B c f d).source

/-- Restricting a full-surface flat chart which contains the underlying
point gives a flat chart on its component. -/
theorem componentFlatChartCover_of_flatChartCover
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (z : ComponentSurface B c)
    (hz : PolygonalBoundaryCoverage.FlatChartCover B z.1) :
    ComponentFlatChartCover B c z := by
  rcases hz with h | h | h | h | h | h | h | h
  · obtain ⟨v, hv⟩ := h
    have hvc : B.rotationSystem.componentOf v = c := by
      rw [PolygonalStrictCharts.squareChart_source] at hv
      obtain ⟨p, hp⟩ := hv
      have hzcomp := z.property
      rw [← hp] at hzcomp
      exact hzcomp
    refine Or.inl ⟨⟨v, hvc⟩, ?_⟩
    rw [PolygonalComponentStrictCharts.squareChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hv
  · obtain ⟨e, he⟩ := h
    have hec :
        B.rotationSystem.componentOf (G.source e) = c := by
      rw [PolygonalStrictCharts.bandChart_source] at he
      obtain ⟨p, hp⟩ := he
      have hzcomp := z.property
      rw [← hp] at hzcomp
      exact hzcomp
    refine Or.inr (Or.inl ⟨⟨e, hec⟩, ?_⟩)
    rw [PolygonalComponentStrictCharts.bandChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact he
  · obtain ⟨f, d, hfd⟩ := h
    refine Or.inr (Or.inr (Or.inl ⟨f, d, ?_⟩))
    rw [PolygonalComponentStrictCharts.capTriangleChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hfd
  · obtain ⟨v, hv⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨v, ?_⟩)))
    rw [PolygonalComponentStrictCharts.isolatedCapChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hv
  · obtain ⟨d, hd⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, ?_⟩))))
    rw [PolygonalComponentStrictCharts.squareBandSeamChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hd
  · obtain ⟨f, d, hfd⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨f, d, ?_⟩)))))
    rw [PolygonalComponentStrictCharts.bandCapSeamChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hfd
  · obtain ⟨f, d, i, hfdi⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨f, d, i, ?_⟩))))))
    rw [PolygonalComponentStrictCharts.squareCapSeamChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hfdi
  · obtain ⟨f, d, hfd⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨f, d, ?_⟩))))))
    rw [PolygonalComponentStrictCharts.capSeamChart,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hfd

/-- Every nonexceptional point of a component containing more than half of
the graph vertices lies in one of the explicit flat charts. -/
theorem componentFlatChartCover_of_dominant_of_not_exceptional
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (z : ComponentSurface B c)
    (hz : z.1 ∉ exceptionalQuotientSet B) :
    ComponentFlatChartCover B c z := by
  obtain ⟨x, hx⟩ := quotientMap_surjective B z.1
  have hxExceptional :
      x ∉ PolygonalGlueBounded.glueExceptionalSet B := by
    intro hxmem
    exact hz ⟨x, hxmem, hx⟩
  obtain hflat | hisolated :=
    PolygonalBoundaryCoverage.flatChartCover_or_isolatedSide_of_not_exceptional
      B x hxExceptional
  · apply componentFlatChartCover_of_flatChartCover B c z
    simpa only [hx] using hflat
  · obtain ⟨v, i, t, ht, hleft | hright⟩ := hisolated
    all_goals
      exfalso
      have hcomponent :
          B.rotationSystem.componentOf v = c := by
        have hzcomp := z.property
        rw [← hx] at hzcomp
        simp only [componentMap_quotientMap] at hzcomp
        first
        | rw [hleft] at hzcomp
        | rw [hright] at hzcomp
        all_goals
          exact hzcomp
      have hone :
          ComponentSphereCentering.componentSize
              B.rotationSystem c = 1 := by
        rw [← hcomponent]
        exact
          ComponentSphereCentering.componentSize_eq_one_of_isIsolated
            B.rotationSystem v v.property
      rw [hone] at hdominant
      omega

end PolygonalComponentFlatCover
end SdpBounds
