import SdpBounds.Proofs.AnalyticOpenPartialHomeomorph
import SdpBounds.Proofs.PolygonalCellCoordinateLift
import SdpBounds.Proofs.PolygonalEndpointChart

/-!
# Analytic compatibility of endpoint and strict-cell charts
-/

open scoped ContDiff Manifold Topology

namespace SdpBounds
namespace PolygonalEndpointCellCompatibility

open AnalyticOpenPartialHomeomorph
open ComplexConeCoordinates
open PolygonalCellCoordinateLift
open PolygonalEndpointChart
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientedCycle
open PolygonalEndpointQuotientCoordinate
open PolygonalEndpointRawCoordinate
open PolygonalEndpointSectorSupport
open PolygonalEndpointSideNeighborhood
open PolygonalEndpointSectorWedge
open PolygonalFlatChartTypes
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- The normalized ray coordinate as an affine function of the ordinary
complex coordinate of a raw polygon. -/
noncomputable def rayAngularAffine
    (B : RibbonBlueprint G) (p : EndpointFlag B) (z : ℂ) : ℂ :=
  (‖rayDerivative B p‖ : ℂ) *
    (rayDerivative B p)⁻¹ *
      (z - rawCoord B (rawPoint B p))

noncomputable def rayAngularAffineDeriv
    (B : RibbonBlueprint G) (p : EndpointFlag B) : ℂ :=
  (‖rayDerivative B p‖ : ℂ) *
    (rayDerivative B p)⁻¹

theorem hasDerivAt_rayAngularAffine
    (B : RibbonBlueprint G) (p : EndpointFlag B) (z : ℂ) :
    HasDerivAt (rayAngularAffine B p)
      (rayAngularAffineDeriv B p) z := by
  unfold rayAngularAffine rayAngularAffineDeriv
  exact (((hasDerivAt_id z).sub_const
    (rawCoord B (rawPoint B p))).const_mul
      ((‖rayDerivative B p‖ : ℂ) *
        (rayDerivative B p)⁻¹)).congr_deriv (by ring)

theorem rayAngularAffineDeriv_ne_zero
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayAngularAffineDeriv B p ≠ 0 := by
  unfold rayAngularAffineDeriv
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (rayDerivative_ne_zero B p)))
    (inv_ne_zero (rayDerivative_ne_zero B p))

theorem rayAngularCoord_cellRawLift
    (B : RibbonBlueprint G) (c : CellIndex B)
    (p : EndpointFlag B) {z : ℂ}
    (hz : z ∈ (cellChart B c).target) :
    rayAngularCoord B p (cellRawLift B c z) =
      rayAngularAffine B p z := by
  unfold rayAngularCoord rayAlignedCoord rayAngularAffine
  rw [rawCoord_cellRawLift B c hz]
  ring

/-- Explicit cone-coordinate formula on one developed endpoint sector. -/
noncomputable def endpointCellFormula
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) (z : ℂ) : ℂ :=
  centeredConePower
    (directedConeExponent B u)
    (directedAngleOffset B u i)
    (developedDirectedAngle B u i)
    (rayAngularAffine B
      (developedOrientedRay B (actualRegularity B) u i).1.2.1 z)

theorem analyticAt_endpointCellFormula
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) {z : ℂ}
    (hz :
      rayAngularAffine B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 z *
          Complex.exp
            (-Complex.I *
              (developedDirectedAngle B u i / 2 : ℝ)) ∈
        Complex.slitPlane) :
    AnalyticAt ℂ (endpointCellFormula B u i) z := by
  unfold endpointCellFormula
  apply
    (analyticAt_centeredConePower
      (directedConeExponent B u)
      (directedAngleOffset B u i)
      (developedDirectedAngle B u i) hz).comp
  unfold rayAngularAffine
  fun_prop

theorem deriv_endpointCellFormula_ne_zero
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) {z : ℂ}
    (hz :
      rayAngularAffine B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 z *
          Complex.exp
            (-Complex.I *
              (developedDirectedAngle B u i / 2 : ℝ)) ∈
        Complex.slitPlane) :
    deriv (endpointCellFormula B u i) z ≠ 0 := by
  let p :=
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1
  let w := rayAngularAffine B p z
  have hout :
      HasDerivAt
        (centeredConePower
          (directedConeExponent B u)
          (directedAngleOffset B u i)
          (developedDirectedAngle B u i))
        (deriv
          (centeredConePower
            (directedConeExponent B u)
            (directedAngleOffset B u i)
            (developedDirectedAngle B u i)) w) w :=
    (analyticAt_centeredConePower
      (directedConeExponent B u)
      (directedAngleOffset B u i)
      (developedDirectedAngle B u i)
      (by simpa [p, w] using hz)).differentiableAt.hasDerivAt
  have hin := hasDerivAt_rayAngularAffine B p z
  have hcomp := hout.comp z hin
  have houter :
      deriv
          (centeredConePower
            (directedConeExponent B u)
            (directedAngleOffset B u i)
            (developedDirectedAngle B u i)) w ≠ 0 :=
    deriv_centeredConePower_ne_zero
      (directedConeExponent_pos B u)
      (by simpa [p, w] using hz)
  change
    deriv
      ((centeredConePower
        (directedConeExponent B u)
        (directedAngleOffset B u i)
        (developedDirectedAngle B u i)) ∘
          rayAngularAffine B p) z ≠ 0
  rw [hcomp.deriv]
  exact mul_ne_zero houter
    (rayAngularAffineDeriv_ne_zero B p)

/-- Every transition from a strict cell chart to an endpoint cone chart is
complex analytic. -/
theorem cell_to_endpoint_mem
    (B : RibbonBlueprint G)
    (c : CellIndex B) (u : EndpointVertex B) :
    (cellChart B c).symm.trans (endpointChart B u) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  let e := (cellChart B c).symm.trans (endpointChart B u)
  apply mem_of_analytic_deriv_ne_zero e
  · intro z hz
    have hz' :
        z ∈ (cellChart B c).target ∧
          (cellChart B c).symm z ∈
            (endpointChart B u).source := by
      simpa only [e, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
        Set.mem_preimage] using hz
    let x := (cellChart B c).symm z
    have hxEq :
        x = quotientMap B (cellRawLift B c z) :=
      cellChart_symm_eq_quotientMap_cellRawLift
        B c hz'.1
    have hxSource : x ∈ endpointChartSource B u := by
      simpa only [endpointChart_source] using hz'.2
    have hrawDomain :
        quotientMap B (cellRawLift B c z) ∈
          endpointChartDomain B u := by
      rw [← hxEq]
      exact endpointCore_subset_domain B u hxSource.1
    let X : RawEndpointStarPoint B u :=
      ⟨cellRawLift B c z,
        endpointChartDomain_preimage_subset B u hrawDomain⟩
    let s : Sector B u := sectorOfPoint B X
    let i : Fin (Fintype.card (Sector B u)) :=
      sectorIndex B s
    let p : EndpointFlag B :=
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1
    have hpiece :
        (cellRawLift B c z) ∈ sectorStarPiece B s :=
      mem_sectorStarPiece_sectorOfPoint B X
    have hcell :
        rawCellIndex B (cellRawLift B c z) =
          rawCellIndex B
            (developedOrientedRay B
              (actualRegularity B) u i).1.1.1 := by
      dsimp only [i, s]
      rw [developedOrientedRay_sectorIndex_rawPoint]
      exact hpiece.1.1.2
    have hne :
        cellRawLift B c z ≠
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1 := by
      intro h
      apply cellRawLift_ne_rawPoint B c z p
      exact h.trans
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.property.symm
    have hslitRaw :=
      developedRay_rotated_mem_slitPlane
        B u i (cellRawLift B c z) hcell hne
    have hslit :
        rayAngularAffine B p z *
            Complex.exp
              (-Complex.I *
                (developedDirectedAngle B u i / 2 : ℝ)) ∈
          Complex.slitPlane := by
      rw [← rayAngularCoord_cellRawLift B c p hz'.1]
      exact hslitRaw
    have hformula :
        AnalyticAt ℂ (endpointCellFormula B u i) z :=
      analyticAt_endpointCellFormula B u i hslit
    have hevent :
        e =ᶠ[𝓝 z] endpointCellFormula B u i := by
      have heCell :
          ∀ᶠ w in 𝓝 z, w ∈ (cellChart B c).target :=
        (cellChart B c).open_target.mem_nhds hz'.1
      have heEndpoint :
          ∀ᶠ w in 𝓝 z,
            (cellChart B c).symm w ∈
              (endpointChart B u).source :=
        ((cellChart B c).continuousAt_symm hz'.1).eventually
          ((endpointChart B u).open_source.mem_nhds hz'.2)
      have hePiece :
          ∀ᶠ w in 𝓝 z,
            cellRawLift B c w ∈ sectorStarPiece B s :=
        (continuousAt_cellRawLift B c hz'.1).eventually
          ((isOpen_sectorStarPiece B s).mem_nhds hpiece)
      filter_upwards [heCell, heEndpoint, hePiece] with
          w hwCell hwEndpoint hwPiece
      have hwEq :
          (cellChart B c).symm w =
            quotientMap B (cellRawLift B c w) :=
        cellChart_symm_eq_quotientMap_cellRawLift
          B c hwCell
      have hwSource :
          (cellChart B c).symm w ∈
            endpointChartSource B u := by
        simpa only [endpointChart_source] using hwEndpoint
      have hwDomain :
          quotientMap B (cellRawLift B c w) ∈
            endpointChartDomain B u := by
        rw [← hwEq]
        exact endpointCore_subset_domain B u hwSource.1
      let W : RawEndpointStarPoint B u :=
        ⟨cellRawLift B c w,
          endpointChartDomain_preimage_subset B u hwDomain⟩
      calc
        e w =
            endpointChart B u ((cellChart B c).symm w) := by
              rfl
        _ = endpointCoord B u ((cellChart B c).symm w) :=
              endpointChart_apply_of_mem B u hwSource
        _ = endpointCoord B u
              (quotientMap B (cellRawLift B c w)) := by
                rw [hwEq]
        _ = rawEndpointCoord B u W := by
              rw [endpointCoord_quotientMap_of_mem
                B u (cellRawLift B c w) hwDomain]
        _ = developedConeCoord B u i
              (cellRawLift B c w) := by
                dsimp only [i]
                exact rawEndpointCoord_eq_on_piece
                  B s W hwPiece
        _ = endpointCellFormula B u i w := by
              unfold developedConeCoord endpointCellFormula
              rw [rayAngularCoord_cellRawLift B c p hwCell]
    exact hformula.congr hevent.symm
  · intro z hz
    have hz' :
        z ∈ (cellChart B c).target ∧
          (cellChart B c).symm z ∈
            (endpointChart B u).source := by
      simpa only [e, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
        Set.mem_preimage] using hz
    let x := (cellChart B c).symm z
    have hxEq :
        x = quotientMap B (cellRawLift B c z) :=
      cellChart_symm_eq_quotientMap_cellRawLift
        B c hz'.1
    have hxSource : x ∈ endpointChartSource B u := by
      simpa only [endpointChart_source] using hz'.2
    have hrawDomain :
        quotientMap B (cellRawLift B c z) ∈
          endpointChartDomain B u := by
      rw [← hxEq]
      exact endpointCore_subset_domain B u hxSource.1
    let X : RawEndpointStarPoint B u :=
      ⟨cellRawLift B c z,
        endpointChartDomain_preimage_subset B u hrawDomain⟩
    let s : Sector B u := sectorOfPoint B X
    let i : Fin (Fintype.card (Sector B u)) :=
      sectorIndex B s
    let p : EndpointFlag B :=
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1
    have hpiece :
        (cellRawLift B c z) ∈ sectorStarPiece B s :=
      mem_sectorStarPiece_sectorOfPoint B X
    have hcell :
        rawCellIndex B (cellRawLift B c z) =
          rawCellIndex B
            (developedOrientedRay B
              (actualRegularity B) u i).1.1.1 := by
      dsimp only [i, s]
      rw [developedOrientedRay_sectorIndex_rawPoint]
      exact hpiece.1.1.2
    have hne :
        cellRawLift B c z ≠
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1 := by
      intro h
      apply cellRawLift_ne_rawPoint B c z p
      exact h.trans
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.property.symm
    have hslitRaw :=
      developedRay_rotated_mem_slitPlane
        B u i (cellRawLift B c z) hcell hne
    have hslit :
        rayAngularAffine B p z *
            Complex.exp
              (-Complex.I *
                (developedDirectedAngle B u i / 2 : ℝ)) ∈
          Complex.slitPlane := by
      rw [← rayAngularCoord_cellRawLift B c p hz'.1]
      exact hslitRaw
    have hevent :
        e =ᶠ[𝓝 z] endpointCellFormula B u i := by
      have heCell :
          ∀ᶠ w in 𝓝 z, w ∈ (cellChart B c).target :=
        (cellChart B c).open_target.mem_nhds hz'.1
      have heEndpoint :
          ∀ᶠ w in 𝓝 z,
            (cellChart B c).symm w ∈
              (endpointChart B u).source :=
        ((cellChart B c).continuousAt_symm hz'.1).eventually
          ((endpointChart B u).open_source.mem_nhds hz'.2)
      have hePiece :
          ∀ᶠ w in 𝓝 z,
            cellRawLift B c w ∈ sectorStarPiece B s :=
        (continuousAt_cellRawLift B c hz'.1).eventually
          ((isOpen_sectorStarPiece B s).mem_nhds hpiece)
      filter_upwards [heCell, heEndpoint, hePiece] with
          w hwCell hwEndpoint hwPiece
      have hwEq :
          (cellChart B c).symm w =
            quotientMap B (cellRawLift B c w) :=
        cellChart_symm_eq_quotientMap_cellRawLift
          B c hwCell
      have hwSource :
          (cellChart B c).symm w ∈
            endpointChartSource B u := by
        simpa only [endpointChart_source] using hwEndpoint
      have hwDomain :
          quotientMap B (cellRawLift B c w) ∈
            endpointChartDomain B u := by
        rw [← hwEq]
        exact endpointCore_subset_domain B u hwSource.1
      let W : RawEndpointStarPoint B u :=
        ⟨cellRawLift B c w,
          endpointChartDomain_preimage_subset B u hwDomain⟩
      calc
        e w =
            endpointChart B u ((cellChart B c).symm w) := by
              rfl
        _ = endpointCoord B u ((cellChart B c).symm w) :=
              endpointChart_apply_of_mem B u hwSource
        _ = endpointCoord B u
              (quotientMap B (cellRawLift B c w)) := by
                rw [hwEq]
        _ = rawEndpointCoord B u W := by
              rw [endpointCoord_quotientMap_of_mem
                B u (cellRawLift B c w) hwDomain]
        _ = developedConeCoord B u i
              (cellRawLift B c w) := by
                dsimp only [i]
                exact rawEndpointCoord_eq_on_piece
                  B s W hwPiece
        _ = endpointCellFormula B u i w := by
              unfold developedConeCoord endpointCellFormula
              rw [rayAngularCoord_cellRawLift B c p hwCell]
    rw [hevent.deriv_eq]
    exact deriv_endpointCellFormula_ne_zero
      B u i hslit

/-- Endpoint-to-cell transitions are analytic as well. -/
theorem endpoint_to_cell_mem
    (B : RibbonBlueprint G)
    (u : EndpointVertex B) (c : CellIndex B) :
    (endpointChart B u).symm.trans (cellChart B c) ∈
      contDiffGroupoid ω 𝓘(ℂ) :=
  (contDiffGroupoid ω 𝓘(ℂ)).symm
    (cell_to_endpoint_mem B c u)

end PolygonalEndpointCellCompatibility
end SdpBounds
