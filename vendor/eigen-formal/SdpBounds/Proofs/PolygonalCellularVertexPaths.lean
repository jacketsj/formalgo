import SdpBounds.Proofs.PolygonalCellularEdgePaths

/-!
# Total cellular vertex and edge paths for one surface component

The cellular cochain complex is indexed by the entire original rotation
system.  For a fixed connected component, vertices and edges outside that
component are harmlessly collapsed to one chosen vertex.  Vertices and
edges inside the component retain the literal square centres and physical
strip paths.
-/

noncomputable section

namespace SdpBounds
namespace PolygonalCellularVertexPaths

open Multigraph
open PolygonalCellularEdgePaths
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- A chosen graph vertex in the rotation-system component `c`. -/
noncomputable def baseVertex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) : G.Vertex :=
  Classical.choose (B.rotationSystem.component_surjective c)

theorem componentOf_baseVertex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    B.rotationSystem.componentOf (baseVertex B c) = c :=
  Classical.choose_spec (B.rotationSystem.component_surjective c)

/-- Project all vertices outside `c` to its chosen base vertex. -/
noncomputable def projectedVertex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : G.Vertex) : G.Vertex :=
  if B.rotationSystem.componentOf v = c then v else baseVertex B c

theorem componentOf_projectedVertex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : G.Vertex) :
    B.rotationSystem.componentOf (projectedVertex B c v) = c := by
  unfold projectedVertex
  split_ifs with h
  · exact h
  · exact componentOf_baseVertex B c

theorem projectedVertex_eq_self
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    {v : G.Vertex}
    (hv : B.rotationSystem.componentOf v = c) :
    projectedVertex B c v = v := by
  simp [projectedVertex, hv]

theorem projectedVertex_eq_base
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    {v : G.Vertex}
    (hv : B.rotationSystem.componentOf v ≠ c) :
    projectedVertex B c v = baseVertex B c := by
  simp [projectedVertex, hv]

/-- Total cellular vertex map into the chosen component surface. -/
noncomputable def vertexPoint
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : G.Vertex) :
    ComponentSurface B c :=
  vertexCenter B c (projectedVertex B c v)
    (componentOf_projectedVertex B c v)

theorem vertexPoint_eq_center
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    {v : G.Vertex}
    (hv : B.rotationSystem.componentOf v = c) :
    vertexPoint B c v = vertexCenter B c v hv := by
  unfold vertexPoint
  subst c
  simp only [projectedVertex_eq_self]

theorem vertexPoint_eq_base
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    {v : G.Vertex}
    (hv : B.rotationSystem.componentOf v ≠ c) :
    vertexPoint B c v =
      vertexCenter B c (baseVertex B c)
        (componentOf_baseVertex B c) := by
  apply Subtype.ext
  simp [vertexPoint, projectedVertex, hv, vertexCenter,
    componentSquarePoint]

private theorem target_not_mem
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) ≠ c) :
    B.rotationSystem.componentOf (G.target e) ≠ c := by
  intro ht
  exact he ((B.rotationSystem.component_sound e).trans ht)

theorem vertexPoint_source_eq_target_of_not_mem
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) ≠ c) :
    vertexPoint B c (G.source e) =
      vertexPoint B c (G.target e) := by
  rw [vertexPoint_eq_base B c he,
    vertexPoint_eq_base B c (target_not_mem B c e he)]

/-- Total cellular edge path.  An edge in `c` uses its literal strip;
every other edge is the constant path at the chosen base vertex. -/
noncomputable def edgePath
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge) :
    Path (vertexPoint B c (G.source e))
      (vertexPoint B c (G.target e)) :=
  if he : B.rotationSystem.componentOf (G.source e) = c then
    (PolygonalCellularEdgePaths.edgePath B c e he).cast
      (vertexPoint_eq_center B c he)
      (vertexPoint_eq_center B c
        ((B.rotationSystem.component_sound e).symm.trans he))
  else
    (Path.refl (vertexPoint B c (G.source e))).cast rfl
      (vertexPoint_source_eq_target_of_not_mem B c e he).symm

theorem edgePath_of_mem
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    edgePath B c e =
      (PolygonalCellularEdgePaths.edgePath B c e he).cast
        (vertexPoint_eq_center B c he)
        (vertexPoint_eq_center B c
          ((B.rotationSystem.component_sound e).symm.trans he)) := by
  simp [edgePath, he]

theorem edgePath_of_not_mem
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) ≠ c) :
    edgePath B c e =
      (Path.refl (vertexPoint B c (G.source e))).cast rfl
        (vertexPoint_source_eq_target_of_not_mem B c e he).symm := by
  simp [edgePath, he]

end PolygonalCellularVertexPaths
end SdpBounds
