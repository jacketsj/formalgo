import SdpBounds.Proofs.PolygonalEndpointPolar
import SdpBounds.Proofs.PolygonalEndpointQuotientCoordinate
import SdpBounds.Proofs.PolygonalEndpointSectorTriangles

/-!
# A full disk in the image of the endpoint coordinate

The sector-triangle radii are now intersected with the selected open
quotient domain.  Finiteness gives one positive radius valid in every
sector, and the explicit polar inverse proves that the descended endpoint
coordinate contains a genuine open complex disk.
-/

namespace SdpBounds
namespace PolygonalEndpointChartSurjectivity

open PolygonalEndpointAngularSelection
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientedCycle
open PolygonalEndpointPolar
open PolygonalEndpointQuotientCoordinate
open PolygonalEndpointRawCoordinate
open PolygonalEndpointSectorTriangles
open PolygonalEndpointSectorSupport
open PolygonalEndpointSideNeighborhood
open PolygonalRawCellEmbedding
open PolygonalSurfaceQuotient

variable {G : Multigraph}

noncomputable def sectorDomainRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  Classical.choose
    (exists_coordBall_subset B
      (developedSector B u i).1
      (quotientMap B ⁻¹' endpointChartDomain B u)
      ((isOpen_endpointChartDomain B u).preimage
        continuous_quotient_mk')
      (by
        change
          quotientMap B (developedSector B u i).1 ∈
            endpointChartDomain B u
        rw [(developedSector B u i).property.2]
        exact vertex_mem_endpointChartDomain B u))

theorem sectorDomainRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < sectorDomainRadius B u i :=
  (Classical.choose_spec
    (exists_coordBall_subset B
      (developedSector B u i).1
      (quotientMap B ⁻¹' endpointChartDomain B u)
      ((isOpen_endpointChartDomain B u).preimage
        continuous_quotient_mk')
      (by
        change
          quotientMap B (developedSector B u i).1 ∈
            endpointChartDomain B u
        rw [(developedSector B u i).property.2]
        exact vertex_mem_endpointChartDomain B u))).1

theorem quotient_mem_domain_of_coord_dist
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hcell :
      rawCellIndex B x =
        rawCellIndex B (developedSector B u i).1)
    (hdist :
      dist (rawCoord B x)
          (rawCoord B (developedSector B u i).1) <
        sectorDomainRadius B u i) :
    quotientMap B x ∈ endpointChartDomain B u :=
  (Classical.choose_spec
    (exists_coordBall_subset B
      (developedSector B u i).1
      (quotientMap B ⁻¹' endpointChartDomain B u)
      ((isOpen_endpointChartDomain B u).preimage
        continuous_quotient_mk')
      (by
        change
          quotientMap B (developedSector B u i).1 ∈
            endpointChartDomain B u
        rw [(developedSector B u i).property.2]
        exact vertex_mem_endpointChartDomain B u))).2
    x hcell hdist

noncomputable def sectorChartRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  min (sectorSafeRadius B u i)
    (sectorDomainRadius B u i)

theorem sectorChartRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < sectorChartRadius B u i :=
  lt_min (sectorSafeRadius_pos B u i)
    (sectorDomainRadius_pos B u i)

/-- One raw radial bound valid in every developed sector. -/
noncomputable def endpointRawRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (sectorChartRadius B u)

theorem endpointRawRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < endpointRawRadius B u := by
  unfold endpointRawRadius
  exact Finset.inf'_mem
    (Set.Ioi (0 : ℝ))
    (by
      intro x hx y hy
      change 0 < x at hx
      change 0 < y at hy
      change 0 < min x y
      exact lt_min hx hy)
    Finset.univ Finset.univ_nonempty
    (sectorChartRadius B u)
    (fun i _ => sectorChartRadius_pos B u i)

theorem endpointRawRadius_le_sector
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    endpointRawRadius B u ≤ sectorChartRadius B u i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Radius of the complex disk after applying the cone power. -/
noncomputable def endpointPoweredRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  endpointRawRadius B u ^ directedConeExponent B u

theorem endpointPoweredRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < endpointPoweredRadius B u :=
  Real.rpow_pos_of_pos (endpointRawRadius_pos B u) _

theorem unpoweredRadius_lt_endpointRawRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (w : ℂ)
    (hw :
      ‖w‖ < endpointPoweredRadius B u) :
    unpoweredRadius (directedConeExponent B u) w <
      endpointRawRadius B u := by
  let κ := directedConeExponent B u
  let r := unpoweredRadius κ w
  let ρ := endpointRawRadius B u
  have hκ : 0 < κ := directedConeExponent_pos B u
  have hρ : 0 < ρ := endpointRawRadius_pos B u
  have hr : 0 ≤ r := by
    exact (Real.rpow_nonneg (norm_nonneg w) _)
  have hrpow :
      r ^ κ = ‖w‖ :=
    unpoweredRadius_rpow (ne_of_gt hκ) w
  by_contra hnot
  have hρr : ρ ≤ r := le_of_not_gt hnot
  have hpowers :
      ρ ^ κ ≤ r ^ κ :=
    Real.rpow_le_rpow hρ.le hρr hκ.le
  dsimp only [endpointPoweredRadius] at hw
  dsimp only [ρ, r, κ] at hpowers hrpow
  rw [hrpow] at hpowers
  exact (not_le_of_gt hw) hpowers

theorem developedConeCoord_eq_selectedPolar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (A : Set.Ico (0 : ℝ) (directedConeAngle B u))
    (r : ℝ) (hr : 0 ≤ r)
    (x : RawCell B)
    (hx :
      rayAngularCoord B
          (developedOrientedRay B (actualRegularity B) u
            (angularSector B u A)).1.2.1 x =
        (r : ℂ) *
          Complex.exp
            (((localAngle B u A : ℝ) : ℂ) *
              Complex.I)) :
    developedConeCoord B u (angularSector B u A) x =
      conePolarValue (directedConeExponent B u)
        (A : ℝ) r := by
  let i := angularSector B u A
  let φ : ℝ := localAngle B u A
  let θ : ℝ := developedDirectedAngle B u i
  unfold developedConeCoord
  rw [hx]
  have hpolar :=
    ComplexConeCoordinates.centeredConePower_polar
      (directedConeExponent B u)
      (directedAngleOffset B u i)
      θ r φ
      (developedDirectedAngle_pos B u i).le
      (developedDirectedAngle_lt_two_pi B u i)
      hr
      (localAngle B u A).property.1
      (localAngle B u A).property.2.le
  change
    ComplexConeCoordinates.centeredConePower
        (directedConeExponent B u)
        (directedAngleOffset B u i) θ
        ((r : ℂ) *
          Complex.exp ((φ : ℂ) * Complex.I)) =
      conePolarValue (directedConeExponent B u) (A : ℝ) r
  rw [show
      ((φ : ℂ) * Complex.I) =
        Complex.I * (φ : ℝ) by ring]
  rw [hpolar]
  unfold conePolarValue
  rw [offset_add_localAngle B u A]

set_option maxHeartbeats 1000000 in
/-- Every point of a definite open complex disk is attained by the
descended endpoint coordinate. -/
theorem endpointCoord_surjective_on_ball
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (w : ℂ)
    (hw : w ∈ Metric.ball (0 : ℂ)
      (endpointPoweredRadius B u)) :
    ∃ z : endpointChartDomain B u,
      endpointCoord B u z.1 = w := by
  by_cases hw0 : w = 0
  · subst w
    exact
      ⟨⟨vertexPoint B u,
          vertex_mem_endpointChartDomain B u⟩,
        endpointCoord_vertexPoint B u⟩
  · have hwNorm :
        ‖w‖ < endpointPoweredRadius B u := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    let κ := directedConeExponent B u
    let α := directedConeAngle B u
    let A : Set.Ico (0 : ℝ) α :=
      unpoweredAngle κ α w
        (directedConeExponent_pos B u)
        (directedConeExponent_mul_angle B u)
    let i := angularSector B u A
    let φ :
        Set.Ico (0 : ℝ)
          (developedDirectedAngle B u i) :=
      localAngle B u A
    let r := unpoweredRadius κ w
    have hr : 0 < r :=
      unpoweredRadius_pos w hw0
    have hrUniform :
        r < endpointRawRadius B u :=
      unpoweredRadius_lt_endpointRawRadius B u w hwNorm
    have hrChart :
        r < sectorChartRadius B u i :=
      hrUniform.trans_le
        (endpointRawRadius_le_sector B u i)
    have hrSafe :
        r < sectorSafeRadius B u i :=
      hrChart.trans_le (min_le_left _ _)
    obtain ⟨x, hxPiece, hxAngular⟩ :=
      exists_raw_of_polar B u i r hr φ hrSafe
    have hxCell :
        rawCellIndex B x =
          rawCellIndex B (developedSector B u i).1 :=
      hxPiece.1.1.2
    have hxDist :
        dist (rawCoord B x)
            (rawCoord B (developedSector B u i).1) =
          r := by
      rw [developedSector_rawPoint B u i]
      rw [← norm_rayAngularCoord B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1 x,
        hxAngular]
      rw [mul_comm (φ : ℂ) Complex.I]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hxDomain :
        quotientMap B x ∈ endpointChartDomain B u := by
      apply quotient_mem_domain_of_coord_dist B u i x
        hxCell
      rw [hxDist]
      exact hrChart.trans_le (min_le_right _ _)
    let z : endpointChartDomain B u :=
      ⟨quotientMap B x, hxDomain⟩
    refine ⟨z, ?_⟩
    rw [endpointCoord_quotientMap_of_mem B u x hxDomain]
    have hraw :
        rawEndpointCoord B u
            ⟨x,
              endpointChartDomain_preimage_subset B u hxDomain⟩ =
          developedConeCoord B u i x := by
      rw [rawEndpointCoord_eq_on_piece B
        (developedSector B u i)
        ⟨x,
          endpointChartDomain_preimage_subset B u hxDomain⟩
        hxPiece]
      congr 2
      unfold sectorIndex developedSector
      exact
        (developedSectorEquiv B
          (actualRegularity B) u).symm_apply_apply i
    rw [hraw]
    have hpolar :
        developedConeCoord B u i x =
          conePolarValue κ (A : ℝ) r := by
      exact developedConeCoord_eq_selectedPolar
        B u A r hr.le x hxAngular
    rw [hpolar]
    exact conePolarValue_unpowered w hw0
      (directedConeExponent_pos B u)
      (directedConeExponent_mul_angle B u)

end PolygonalEndpointChartSurjectivity
end SdpBounds
