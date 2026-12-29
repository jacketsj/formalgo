import SdpBounds.Proofs.PolygonalEndpointRawTransition

/-!
# Descent of the endpoint coordinate to the polygonal quotient

The refined raw star contains the full fiber of the quotient endpoint.
Closedness of the quotient relation supplies an open quotient neighborhood
whose complete preimage lies in that star.  The continuous raw coordinate
is constant on equivalence classes there, so it descends to a continuous
complex coordinate on the open quotient neighborhood.
-/

namespace SdpBounds
namespace PolygonalEndpointQuotientCoordinate

open scoped Topology

open PolygonalEndpointCombinatorics
open PolygonalEndpointRawCoordinate
open PolygonalEndpointRawTransition
open PolygonalEndpointSideNeighborhood
open PolygonalGlueClosed
open PolygonalSurfaceQuotient
open Topology

variable {G : Multigraph}

/-- A canonical open endpoint-star neighborhood obtained from the closed
quotient relation. -/
noncomputable def endpointChartDomain
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Set (PolygonalSurface B) :=
  Classical.choose (exists_open_endpointStar B u)

theorem isOpen_endpointChartDomain
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsOpen (endpointChartDomain B u) :=
  (Classical.choose_spec (exists_open_endpointStar B u)).1

theorem vertex_mem_endpointChartDomain
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    vertexPoint B u ∈ endpointChartDomain B u :=
  (Classical.choose_spec (exists_open_endpointStar B u)).2.1

theorem endpointChartDomain_preimage_subset
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    quotientMap B ⁻¹' endpointChartDomain B u ⊆
      rawEndpointStar B u :=
  (Classical.choose_spec (exists_open_endpointStar B u)).2.2

/-- A raw representative in the chart domain, viewed as a point of the
refined raw star. -/
def rawDomainToStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    {x : RawCell B //
      quotientMap B x ∈ endpointChartDomain B u} →
      RawEndpointStarPoint B u :=
  fun x =>
    ⟨x.1, endpointChartDomain_preimage_subset B u x.2⟩

theorem continuous_rawDomainToStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Continuous (rawDomainToStar B u) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- Extend the raw chart coordinate by zero outside the selected quotient
domain.  This auxiliary function is used only to invoke `Quotient.lift`;
continuity is asserted for its restriction to the open domain. -/
noncomputable def extendedRawEndpointCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    RawCell B → ℂ := by
  classical
  exact fun x =>
    if hx : quotientMap B x ∈ endpointChartDomain B u then
      rawEndpointCoord B u
        ⟨x, endpointChartDomain_preimage_subset B u hx⟩
    else 0

theorem extendedRawEndpointCoord_eq_of_eqvGen
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    {x y : RawCell B}
    (hxy : Relation.EqvGen (ElementaryGlue B) x y) :
    extendedRawEndpointCoord B u x =
      extendedRawEndpointCoord B u y := by
  have hquot : quotientMap B x = quotientMap B y :=
    @Quotient.sound _ (SurfaceSetoid B) x y hxy
  by_cases hx :
      quotientMap B x ∈ endpointChartDomain B u
  · have hy :
        quotientMap B y ∈ endpointChartDomain B u := by
      rwa [← hquot]
    simp only [extendedRawEndpointCoord, hx, hy,
      dite_true]
    exact rawEndpointCoord_eq_of_eqvGen B u
      ⟨x, endpointChartDomain_preimage_subset B u hx⟩
      ⟨y, endpointChartDomain_preimage_subset B u hy⟩ hxy
  · have hy :
        quotientMap B y ∉ endpointChartDomain B u := by
      rwa [← hquot]
    simp [extendedRawEndpointCoord, hx, hy]

/-- The descended complex-valued endpoint coordinate.  Its meaningful
domain is `endpointChartDomain`; the value outside is immaterial. -/
noncomputable def endpointCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    PolygonalSurface B → ℂ :=
  Quotient.lift
    (extendedRawEndpointCoord B u)
    (fun _ _ h =>
      extendedRawEndpointCoord_eq_of_eqvGen B u h)

@[simp] theorem endpointCoord_quotientMap_of_mem
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (x : RawCell B)
    (hx : quotientMap B x ∈ endpointChartDomain B u) :
    endpointCoord B u (quotientMap B x) =
      rawEndpointCoord B u
        ⟨x, endpointChartDomain_preimage_subset B u hx⟩ := by
  change extendedRawEndpointCoord B u x =
    rawEndpointCoord B u
      ⟨x, endpointChartDomain_preimage_subset B u hx⟩
  simp [extendedRawEndpointCoord, hx]

/-- The descended coordinate is continuous on its open quotient domain. -/
theorem continuous_endpointCoord_restrict
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Continuous
      (fun x : endpointChartDomain B u =>
        endpointCoord B u x.1) := by
  let q :=
    (endpointChartDomain B u).restrictPreimage
      (quotientMap B)
  have hq : IsQuotientMap q :=
    isQuotientMap_quotient_mk'.restrictPreimage_isOpen
      (isOpen_endpointChartDomain B u)
  apply hq.continuous_iff.mpr
  have hraw :
      Continuous
        (fun x :
            {x : RawCell B //
              quotientMap B x ∈ endpointChartDomain B u} =>
          rawEndpointCoord B u (rawDomainToStar B u x)) :=
    (continuous_rawEndpointCoord B u).comp
      (continuous_rawDomainToStar B u)
  exact hraw.congr fun x =>
    (endpointCoord_quotientMap_of_mem B u x.1 x.2).symm

@[simp] theorem endpointCoord_vertexPoint
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    endpointCoord B u (vertexPoint B u) = 0 := by
  let s : PolygonalEndpointLink.Sector B u :=
    Classical.choice inferInstance
  have hsDomain :
      quotientMap B s.1 ∈ endpointChartDomain B u := by
    rw [s.property.2]
    exact vertex_mem_endpointChartDomain B u
  rw [← s.property.2,
    endpointCoord_quotientMap_of_mem B u s.1 hsDomain]
  exact rawEndpointCoord_eq_zero_of_endpoint B u
    ⟨s.1, endpointChartDomain_preimage_subset B u hsDomain⟩
    s.property.1

/-- On the endpoint chart domain, the cone origin has exactly the quotient
endpoint as its fiber. -/
theorem endpointCoord_eq_zero_iff
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (z : endpointChartDomain B u) :
    endpointCoord B u z.1 = 0 ↔
      z.1 = vertexPoint B u := by
  obtain ⟨x, hxquot⟩ :=
    quotientMap_surjective B z.1
  have hxDomain :
      quotientMap B x ∈ endpointChartDomain B u := by
    rw [hxquot]
    exact z.property
  let X : RawEndpointStarPoint B u :=
    ⟨x, endpointChartDomain_preimage_subset B u hxDomain⟩
  constructor
  · intro hzero
    rw [← hxquot,
      endpointCoord_quotientMap_of_mem B u x hxDomain] at hzero
    have hxraw :
        x = (sectorOfPoint B X).1 :=
      (rawEndpointCoord_eq_zero_iff B X).mp hzero
    calc
      z.1 = quotientMap B x := hxquot.symm
      _ = quotientMap B (sectorOfPoint B X).1 := by rw [hxraw]
      _ = vertexPoint B u := (sectorOfPoint B X).property.2
  · intro hz
    rw [hz]
    exact endpointCoord_vertexPoint B u

end PolygonalEndpointQuotientCoordinate
end SdpBounds
