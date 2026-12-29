import SdpBounds.Proofs.PolygonalEndpointSeamCompatibility

/-!
# Pairwise compatibility of polygonal endpoint charts

The refined raw stars of two different quotient vertices are disjoint.
Consequently two endpoint chart domains can overlap only when their
endpoint indices are equal, and endpoint-to-endpoint compatibility reduces
to the self-transition.
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace PolygonalEndpointPairCompatibility

open AtlasLocalMediation
open PolygonalEndpointChart
open PolygonalEndpointCombinatorics
open PolygonalEndpointLink
open PolygonalEndpointNeighborhood
open PolygonalEndpointQuotientCoordinate
open PolygonalEndpointSideNeighborhood
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- A raw point cannot lie in refined stars belonging to two different
quotient endpoints. -/
theorem endpoint_eq_of_mem_rawEndpointStar
    (B : RibbonBlueprint G)
    {u v : EndpointVertex B} {x : RawCell B}
    (hu : x ∈ rawEndpointStar B u)
    (hv : x ∈ rawEndpointStar B v) :
    u = v := by
  rw [rawEndpointStar] at hu hv
  obtain ⟨su, hsu⟩ := Set.mem_iUnion.mp hu
  obtain ⟨sv, hsv⟩ := Set.mem_iUnion.mp hv
  by_cases huvRaw : su.1 = sv.1
  · apply injective_vertexPoint B
    rw [← su.property.2, ← sv.property.2, huvRaw]
  · have hdisjoint :=
      disjoint_separatingOpen B
        su.property.1 sv.property.1 huvRaw
    exact False.elim
      (Set.disjoint_left.mp hdisjoint
        hsu.1.1.1 hsv.1.1.1)

/-- Two endpoint coordinate domains overlap only for the same endpoint. -/
theorem endpoint_eq_of_mem_both_domains
    (B : RibbonBlueprint G)
    {u v : EndpointVertex B}
    {z : PolygonalSurface B}
    (hu : z ∈ endpointChartDomain B u)
    (hv : z ∈ endpointChartDomain B v) :
    u = v := by
  obtain ⟨x, hx⟩ := quotientMap_surjective B z
  apply endpoint_eq_of_mem_rawEndpointStar B
  · exact endpointChartDomain_preimage_subset B u
      (show quotientMap B x ∈ endpointChartDomain B u by
        rwa [hx])
  · exact endpointChartDomain_preimage_subset B v
      (show quotientMap B x ∈ endpointChartDomain B v by
        rwa [hx])

/-- Every endpoint-to-endpoint transition is analytic. -/
theorem endpoint_endpoint_mem
    (B : RibbonBlueprint G)
    (u v : EndpointVertex B) :
    (endpointChart B u).symm.trans (endpointChart B v) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply mem_of_locally_via
  intro z hz
  have hz' :
      z ∈ (endpointChart B u).target ∧
        (endpointChart B u).symm z ∈
          (endpointChart B v).source := by
    simpa only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
      Set.mem_preimage] using hz
  let x := (endpointChart B u).symm z
  have hxu :
      x ∈ endpointChartSource B u := by
    simpa only [endpointChart_source] using
      (endpointChart B u).map_target hz'.1
  have hxv :
      x ∈ endpointChartSource B v := by
    simpa only [endpointChart_source] using hz'.2
  have huv : u = v :=
    endpoint_eq_of_mem_both_domains B
      (endpointCore_subset_domain B u hxu.1)
      (endpointCore_subset_domain B v hxv.1)
  subst v
  exact
    ⟨endpointChart B u,
      (endpointChart B u).map_target hz'.1,
      symm_trans_mem_contDiffGroupoid _,
      symm_trans_mem_contDiffGroupoid _⟩

end PolygonalEndpointPairCompatibility
end SdpBounds
