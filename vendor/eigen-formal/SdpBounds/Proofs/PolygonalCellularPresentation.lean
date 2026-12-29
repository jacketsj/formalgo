import SdpBounds.Proofs.CellularHolomorphicRankBound
import SdpBounds.Proofs.ComponentSphereCentering
import SdpBounds.Proofs.PolygonalCellularPrimitiveLocal

/-!
# The cellular period presentation of a polygonal component

The literal vertex and edge paths in the polygonal ribbon surface satisfy
both fields of `CellularHolomorphicRankBound.Presentation`: face periods
vanish by the explicit cap/ribbon boundary calculation, and a
vertex-coboundary edge period gives a global cellwise primitive.  This
supplies the unconditional analytic genus bound needed by the SDP
argument.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace SdpBounds
namespace PolygonalCellularPresentation

open CellularHolomorphicRankBound
open ComponentSphereCentering
open Jacobians
open Multigraph
open PolygonalCellularFacePeriod
open PolygonalCellularPrimitiveLocal
open PolygonalCellularVertexPaths
open PolygonalSurfaceComponents
open RibbonCellComplex

variable {G : Multigraph}
variable
    {B : RibbonBlueprint G}
    {c : B.rotationSystem.Component}
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]

/-- The explicit cellular period presentation of any component which is
not the component of an isolated graph vertex. -/
noncomputable def presentation
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c) :
    Presentation B.rotationSystem (ComponentSurface B c) where
  vertexPoint := vertexPoint B c
  edgePath := edgePath B c
  baseVertex := baseVertex B c
  face_integral_zero := by
    intro η σ
    exact twoCellEdgeIntegral_eq_zero η σ
  loops_zero_of_edge_coboundary := by
    intro η φ hedge q
    exact
      loops_zero_of_edge_coboundary
        η φ hedge hnonisolated
        (vertexPoint B c (baseVertex B c)) q

/-- The analytic genus of a non-isolated polygonal component is at most
twice the genus of the complete rotation system. -/
theorem genus_le_two_mul_of_nonisolated
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c) :
    genus (ComponentSurface B c) ≤
      2 * B.rotationSystem.genus :=
  genus_le_two_mul (presentation B c hnonisolated)

/-- A component containing strictly more than half of at least two graph
vertices cannot be an isolated-vertex component. -/
theorem nonisolated_of_dominant
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * componentSize B.rotationSystem c) :
    ∀ v : IsolatedVertex G,
      B.rotationSystem.componentOf v ≠ c := by
  intro v hv
  have hone :
      componentSize B.rotationSystem c = 1 := by
    rw [← hv]
    exact componentSize_eq_one_of_isIsolated
      B.rotationSystem v v.property
  rw [hone] at hdominant
  omega

/-- Unconditional analytic genus bound for every dominant polygonal
component used in the main argument. -/
theorem genus_le_two_mul_of_dominant
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * componentSize B.rotationSystem c) :
    genus (ComponentSurface B c) ≤
      2 * B.rotationSystem.genus :=
  genus_le_two_mul_of_nonisolated
    (nonisolated_of_dominant hn hdominant)

end PolygonalCellularPresentation
end SdpBounds
