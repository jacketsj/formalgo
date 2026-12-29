import SdpBounds.Proofs.PolygonalEndpointChart
import SdpBounds.Proofs.PolygonalFlatAtlas

/-!
# Endpoint charts in a fixed polygonal component

The full-surface endpoint charts are restricted to the clopen component
fibres and adjoined to the existing finite flat-chart family.  On a
dominant component this finite family covers every point.
-/

namespace SdpBounds
namespace PolygonalComponentEndpointAtlas

open Multigraph
open PolygonalEndpointChart
open PolygonalEndpointCombinatorics
open PolygonalEnergyCells
open PolygonalFlatAtlas
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- Quotient endpoints lying in one fixed rotation-system component. -/
abbrev ComponentEndpoint
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  {u : EndpointVertex B //
    componentMap B (vertexPoint B u) = c}

noncomputable instance componentEndpointFintype
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Fintype (ComponentEndpoint B c) :=
  Fintype.ofFinite _

/-- Endpoint cone chart restricted to one clopen component. -/
noncomputable def componentEndpointChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (u : ComponentEndpoint B c) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (endpointChart B u.1).subtypeRestr
    (PolygonalComponentStrictCharts.componentOpenNonempty B c)

theorem componentEndpoint_mem_source
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (u : ComponentEndpoint B c) :
    (⟨vertexPoint B u.1, u.2⟩ :
      ComponentSurface B c) ∈
        (componentEndpointChart B c u).source := by
  rw [componentEndpointChart,
    OpenPartialHomeomorph.subtypeRestr_source]
  exact vertex_mem_endpointChart B u.1

/-- All flat and endpoint charts on a component. -/
abbrev ChartIndex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  FlatChartIndex B c ⊕ ComponentEndpoint B c

noncomputable instance chartIndexFintype
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Fintype (ChartIndex B c) :=
  Fintype.ofFinite _

noncomputable def chart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    ChartIndex B c →
      OpenPartialHomeomorph (ComponentSurface B c) ℂ
  | Sum.inl i => flatChart B c i
  | Sum.inr u => componentEndpointChart B c u

@[simp] theorem chart_flat
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : FlatChartIndex B c) :
    chart B c (Sum.inl i) = flatChart B c i :=
  rfl

@[simp] theorem chart_endpoint
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (u : ComponentEndpoint B c) :
    chart B c (Sum.inr u) =
      componentEndpointChart B c u :=
  rfl

/-- On a dominant component, the finite flat-plus-endpoint family covers
the entire component surface. -/
theorem cover
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (z : ComponentSurface B c) :
    ∃ i : ChartIndex B c, z ∈ (chart B c i).source := by
  by_cases hz :
      z.1 ∈
        PolygonalComponentFlatCover.exceptionalQuotientSet B
  · rw [← range_vertexPoint B] at hz
    obtain ⟨u, hu⟩ := hz
    have huc :
        componentMap B (vertexPoint B u) = c := by
      rw [hu]
      exact z.2
    let U : ComponentEndpoint B c := ⟨u, huc⟩
    refine ⟨Sum.inr U, ?_⟩
    have hzU :
        z = ⟨vertexPoint B U.1, U.2⟩ := by
      apply Subtype.ext
      exact hu.symm
    rw [hzU, chart_endpoint]
    exact componentEndpoint_mem_source B c U
  · obtain ⟨i, hi⟩ :=
      exists_flatChart_of_dominant_of_not_exceptional
        B c hn hdominant z hz
    exact ⟨Sum.inl i, hi⟩

end PolygonalComponentEndpointAtlas
end SdpBounds
