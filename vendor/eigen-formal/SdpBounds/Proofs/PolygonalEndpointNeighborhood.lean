import SdpBounds.Proofs.PolygonalEndpointLink
import Mathlib.Topology.Separation.Hausdorff

/-!
# Saturated neighborhoods of polygonal endpoint classes

The quotient map is closed, while the raw endpoint set is finite.  We first
separate all distinct raw endpoint occurrences by pairwise disjoint open
sets.  For any one quotient endpoint, their union contains its entire
equivalence class.  Closedness of the quotient map then shrinks that union
to the full preimage of an open neighborhood in the polygonal surface.

This file is purely point-set topology.  Metric sector shapes and the
powered cone coordinate are imposed on these separated neighborhoods in
the subsequent endpoint-chart construction.
-/

namespace SdpBounds
namespace PolygonalEndpointNeighborhood

open PolygonalEndpointCombinatorics
open PolygonalEndpointLink
open PolygonalGlueClosed
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- A simultaneous choice of pairwise disjoint open neighborhoods of every
raw polygonal endpoint. -/
noncomputable def separatingOpen
    (B : RibbonBlueprint G) : RawCell B → Set (RawCell B) :=
  Classical.choose
    ((glueEndpointSet_finite B).t2_separation)

theorem mem_separatingOpen
    (B : RibbonBlueprint G) (x : RawCell B) :
    x ∈ separatingOpen B x :=
  (Classical.choose_spec
    ((glueEndpointSet_finite B).t2_separation)).1 x |>.1

theorem isOpen_separatingOpen
    (B : RibbonBlueprint G) (x : RawCell B) :
    IsOpen (separatingOpen B x) :=
  (Classical.choose_spec
    ((glueEndpointSet_finite B).t2_separation)).1 x |>.2

theorem disjoint_separatingOpen
    (B : RibbonBlueprint G)
    {x y : RawCell B}
    (hx : x ∈ glueEndpointSet B)
    (hy : y ∈ glueEndpointSet B)
    (hxy : x ≠ y) :
    Disjoint (separatingOpen B x) (separatingOpen B y) :=
  (Classical.choose_spec
    ((glueEndpointSet_finite B).t2_separation)).2 hx hy hxy

/-- The separated raw star of one quotient endpoint: one disjoint open
piece around each distinct incident raw sector. -/
noncomputable def separatedRawStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Set (RawCell B) :=
  ⋃ x : IncidentRawEndpoint B u, separatingOpen B x.1

theorem isOpen_separatedRawStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsOpen (separatedRawStar B u) := by
  apply isOpen_iUnion
  intro x
  exact isOpen_separatingOpen B x.1

theorem incident_mem_separatedRawStar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (x : IncidentRawEndpoint B u) :
    x.1 ∈ separatedRawStar B u :=
  Set.mem_iUnion.mpr ⟨x, mem_separatingOpen B x.1⟩

/-- Every raw representative of the quotient endpoint belongs to its
separated raw star. -/
theorem fiber_subset_separatedRawStar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    {x : RawCell B}
    (hx : quotientMap B x = vertexPoint B u) :
    x ∈ separatedRawStar B u := by
  let x₀ : IncidentRawEndpoint B u := Classical.choice inferInstance
  have hsetoid : Relation.EqvGen (ElementaryGlue B) x x₀.1 :=
    Quotient.exact (hx.trans x₀.property.2.symm)
  have hxEndpoint : x ∈ glueEndpointSet B :=
    (eqvGen_preserves_endpointSet B hsetoid).mpr x₀.property.1
  exact incident_mem_separatedRawStar B u
    ⟨x, hxEndpoint, hx⟩

/-- There is an open neighborhood of an endpoint in the polygonal surface
whose complete raw preimage stays inside the separated raw star. -/
theorem exists_open_vertexStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    ∃ V : Set (PolygonalSurface B),
      IsOpen V ∧ vertexPoint B u ∈ V ∧
        quotientMap B ⁻¹' V ⊆ separatedRawStar B u := by
  exact
    ClosedRelationQuotient.exists_open_quotient_nhds_preimage_subset
      (SurfaceSetoid B)
      (PolygonalGlueBounded.isClosed_surfaceSetoidGraph B)
      (vertexPoint B u)
      (isOpen_separatedRawStar B u)
      (fun x hx => fiber_subset_separatedRawStar B u hx)

end PolygonalEndpointNeighborhood
end SdpBounds
