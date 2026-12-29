import SdpBounds.Proofs.ComponentSphereCentering
import SdpBounds.Proofs.PolygonalSquareMeasure
import SdpBounds.Proofs.PolygonalSurfaceComponents

/-!
# Square-area measure on one polygonal component

This file restricts the canonical square parameterizations to a fixed
rotation-system component.  A zero-edge auxiliary multigraph is used only
to reuse the finite-indexed measure package; its vertex type is literally
the fibre of `componentOf`.
-/

open scoped unitInterval

namespace SdpBounds
namespace PolygonalComponentSquareMeasure

open Multigraph
open PolygonalSurfaceQuotient
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- The vertices belonging to one rotation-system component. -/
abbrev ComponentVertex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  {v : G.Vertex // B.rotationSystem.componentOf v = c}

/-- A bookkeeping graph whose vertices are exactly one component fibre.
It has no edges and is used solely as the finite index type in
`VertexSquareMeasure.Charts`. -/
noncomputable abbrev componentVertexGraph
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Multigraph where
  Vertex := ComponentVertex B c
  Edge := Empty
  vertexFintype := inferInstance
  edgeFintype := Fintype.ofFinite _
  vertexDecidableEq := Classical.decEq _
  edgeDecidableEq := Classical.decEq _
  source := Empty.elim
  target := Empty.elim
  loopless := fun e => e.elim

noncomputable instance componentVertex_nonempty
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Nonempty (ComponentVertex B c) := by
  obtain ⟨v, hv⟩ :=
    B.rotationSystem.component_surjective c
  exact ⟨⟨v, hv⟩⟩

/-- The canonical square map, now landing in the actual component
subspace. -/
def componentSquareMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c)
    (p : unitInterval × unitInterval) :
    ComponentSurface B c :=
  ⟨squareMap B v
      (PolygonalSquareMeasure.unitSquareCell p),
    by simpa using v.property⟩

theorem continuous_componentSquareMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c) :
    Continuous (componentSquareMap B c v) := by
  apply Continuous.subtype_mk
  exact (continuous_squareMap B v).comp
    PolygonalSquareMeasure.continuous_unitSquareCell

theorem componentSquareMap_fibre_null
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c)
    (x : ComponentSurface B c) :
    SquareEstimate.squareMeasure
      (componentSquareMap B c v ⁻¹' ({x} : Set _)) = 0 := by
  have heq :
      componentSquareMap B c v ⁻¹' ({x} : Set _) =
        (fun p : unitInterval × unitInterval =>
          squareMap B v
            (PolygonalSquareMeasure.unitSquareCell p)) ⁻¹'
          ({(x : PolygonalSurface B)} : Set _) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff,
      componentSquareMap]
    exact Subtype.ext_iff
  rw [heq]
  exact PolygonalSquareMeasure.square_fibre_null B v x

/-- Canonical square charts for precisely the vertices of one component. -/
noncomputable def canonicalCharts
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    VertexSquareMeasure.Charts
      (componentVertexGraph B c) (ComponentSurface B c) where
  toFun := componentSquareMap B c
  measurable := fun v =>
    (continuous_componentSquareMap B c v).measurable
  null_fibre := componentSquareMap_fibre_null B c

theorem componentVertex_card
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Fintype.card (componentVertexGraph B c).Vertex =
      ComponentSphereCentering.componentSize B.rotationSystem c := by
  classical
  rw [ComponentSphereCentering.componentSize]
  exact @Set.fintypeCard_eq_ncard _
    {v : G.Vertex | B.rotationSystem.componentOf v = c}
    inferInstance

end PolygonalComponentSquareMeasure
end SdpBounds
