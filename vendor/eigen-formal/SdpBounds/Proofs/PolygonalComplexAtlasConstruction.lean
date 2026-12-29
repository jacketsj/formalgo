import SdpBounds.Proofs.PolygonalFullAtlas
import SdpBounds.Proofs.PolygonalComplexCertificate
import SdpBounds.Proofs.PolygonalCellularPresentation

/-!
# Constructing the dominant component complex atlas

Once full-surface chart compatibility is established, this file performs
all remaining instance and atlas-membership bookkeeping for a dominant
rotation-system component.
-/

open scoped ContDiff Manifold Topology

namespace SdpBounds
namespace PolygonalComplexAtlasConstruction

open Multigraph
open PolygonalComponentEndpointAtlas
open PolygonalEnergyCells
open PolygonalFlatAtlas
open PolygonalFullAtlas
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- The finite complex atlas on a dominant component. -/
noncomputable def atlasData
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (hfull :
      ∀ i j : FullChartIndex B,
        (fullChart B i).symm.trans (fullChart B j) ∈
          contDiffGroupoid ω 𝓘(ℂ)) :
    FiniteComplexAtlas.Data (ComponentSurface B c) where
  Index := ChartIndex B c
  chart := chart B c
  cover := cover B c hn hdominant
  compatible :=
    component_compatible_of_full B c hfull

/-- The canonical atlas, using the proved compatibility of the full chart
family. -/
noncomputable def canonicalAtlasData
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c) :
    FiniteComplexAtlas.Data (ComponentSurface B c) :=
  atlasData B c hn hdominant (fullChart_mem B)

/-- Every component square chart is literally present in the constructed
atlas. -/
theorem square_mem
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (hfull :
      ∀ i j : FullChartIndex B,
        (fullChart B i).symm.trans (fullChart B j) ∈
          contDiffGroupoid ω 𝓘(ℂ))
    (v : ComponentVertex B c) :
    let A := atlasData B c hn hdominant hfull
    letI := A.toChartedSpace
    PolygonalComponentStrictCharts.squareChart B c v ∈
      atlas ℂ (ComponentSurface B c) := by
  let A := atlasData B c hn hdominant hfull
  letI := A.toChartedSpace
  exact A.chart_mem_atlas (Sum.inl (Sum.inl v))

/-- Every component band chart is literally present in the constructed
atlas. -/
theorem band_mem
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (hfull :
      ∀ i j : FullChartIndex B,
        (fullChart B i).symm.trans (fullChart B j) ∈
          contDiffGroupoid ω 𝓘(ℂ))
    (e : ComponentEdge B c) :
    let A := atlasData B c hn hdominant hfull
    letI := A.toChartedSpace
    PolygonalComponentStrictCharts.bandChart B c e ∈
      atlas ℂ (ComponentSurface B c) := by
  let A := atlasData B c hn hdominant hfull
  letI := A.toChartedSpace
  exact A.chart_mem_atlas
    (Sum.inl (Sum.inr (Sum.inl e)))

/-- Full chart compatibility plus the independently proved genus comparison
produce the exact certificate consumed by the analytic energy assembly. -/
noncomputable def certificate
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (hfull :
      ∀ i j : FullChartIndex B,
        (fullChart B i).symm.trans (fullChart B j) ∈
          contDiffGroupoid ω 𝓘(ℂ))
    (hgenus :
      let A := atlasData B c hn hdominant hfull
      letI := A.toChartedSpace
      letI := A.toIsManifold
      genus (ComponentSurface B c) ≤ 2 * B.genus) :
    PolygonalComplexCertificate.Certificate B c := by
  let A := atlasData B c hn hdominant hfull
  letI : ChartedSpace ℂ (ComponentSurface B c) :=
    A.toChartedSpace
  letI : IsManifold 𝓘(ℂ) ω (ComponentSurface B c) :=
    A.toIsManifold
  exact
    { square_mem := square_mem B c hn hdominant hfull
      band_mem := band_mem B c hn hdominant hfull
      genus_le := hgenus }

/-- The canonical complex certificate.  Its complex structure is the
explicit finite atlas and its genus comparison is the cellular period
theorem, so it has no external hypothesis. -/
noncomputable def canonicalCertificate
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c) :
    PolygonalComplexCertificate.Certificate B c := by
  let A := canonicalAtlasData B c hn hdominant
  letI : ChartedSpace ℂ (ComponentSurface B c) :=
    A.toChartedSpace
  letI : IsManifold 𝓘(ℂ) ω (ComponentSurface B c) :=
    A.toIsManifold
  apply certificate B c hn hdominant (fullChart_mem B)
  exact
    @PolygonalCellularPresentation.genus_le_two_mul_of_dominant
      G B c inferInstance A.toChartedSpace A.toIsManifold
      hn hdominant

end PolygonalComplexAtlasConstruction
end SdpBounds
