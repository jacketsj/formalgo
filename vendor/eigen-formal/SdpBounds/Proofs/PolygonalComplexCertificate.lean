import SdpBounds.Proofs.PolygonalDominantAssembly

/-!
# Exact certificate boundary for the polygonal complex structure

This file gives the typed boundary between the literal polygonal quotient,
its strict charts, the cellular genus comparison, and the downstream
analytic energy argument.

The structure is a proof interface, not an assumption in a headline theorem:
`PolygonalComplexAtlasConstruction.canonicalCertificate` constructs it.
Its fields make it impossible to hide either the complex atlas or the genus
comparison inside an opaque realization predicate.
-/

open scoped Manifold ContDiff Topology

namespace SdpBounds
namespace PolygonalComplexCertificate

open Multigraph
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- A kernel-checkable natural complex structure on one component of the
polygonal surface, including exactly the atlas-membership facts consumed by
the energy proof and the comparison with the certified rotation genus. -/
structure Certificate
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) where
  /-- The complex charts on the existing quotient topology. -/
  [chartedSpace : ChartedSpace ℂ (ComponentSurface B c)]
  /-- Holomorphic compatibility of the charts. -/
  [isManifold :
    IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
  /-- Literal Euclidean square coordinates occur in the atlas. -/
  square_mem :
    ∀ v : ComponentVertex B c,
      PolygonalComponentStrictCharts.squareChart B c v ∈
        atlas ℂ (ComponentSurface B c)
  /-- Literal Euclidean band coordinates occur in the atlas. -/
  band_mem :
    ∀ e : ComponentEdge B c,
      PolygonalComponentStrictCharts.bandChart B c e ∈
        atlas ℂ (ComponentSurface B c)
  /-- The analytic genus of this component is bounded by twice the total
  Euler genus certified by the rotation system.  This is the exact
  complex-cellular rank bound proved by the explicit period
  presentation. -/
  genus_le : genus (ComponentSurface B c) ≤ 2 * B.genus

/-- A certificate immediately supplies the complete dominant-component
analytic data. -/
theorem nonempty_dominant_data
    [Nonempty G.Vertex]
    {g : ℕ}
    (B : RibbonBlueprint G)
    (hBg : B.genus ≤ g)
    (c : B.rotationSystem.Component)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (A : Certificate B c) :
    Nonempty (RibbonAnalyticAssembly.Data G (2 * g) B) := by
  letI : ChartedSpace ℂ (ComponentSurface B c) := A.chartedSpace
  letI : IsManifold 𝓘(ℂ) ω (ComponentSurface B c) := A.isManifold
  apply PolygonalDominantAssembly.nonempty_data_of_polygonalAtlas
    (2 * g) B c hdominant A.square_mem A.band_mem
  exact A.genus_le.trans (Nat.mul_le_mul_left 2 hBg)

end PolygonalComplexCertificate
end SdpBounds
