import SdpBounds.Proofs.PolygonalComponentStrictCharts
import SdpBounds.Proofs.PolygonalStripEnergyCells

/-!
# Holomorphic coordinates on the three physical strip pieces

The physical source collar, band, and target collar are read in the
oriented complex coordinates

* `start - i z`,
* `z`,
* `start + width + i z - i`.

These formulas encode the reversed transverse coordinate at the two band
attachments.  In particular they are complex affine (not
antiholomorphic), which is the orientation fact needed by the conformal
energy calculation.
-/

namespace SdpBounds
namespace PolygonalStripHolomorphicCoordinates

open PolygonalEnergyCells
open PolygonalInteriorCharts
open PolygonalPlanarCoordinates
open PolygonalSurfaceComponents

variable {G : Multigraph}

noncomputable def sourceCoord
    (B : RibbonBlueprint G) (e : G.Edge) (z : ℂ) : ℂ :=
  (RibbonPlacement.intervalStart B (e, false) : ℂ) -
    Complex.I * z

noncomputable def targetCoord
    (B : RibbonBlueprint G) (e : G.Edge) (z : ℂ) : ℂ :=
  (RibbonPlacement.intervalStart B (e, true) + B.width e : ℂ) +
    Complex.I * z - Complex.I

theorem differentiable_sourceCoord
    (B : RibbonBlueprint G) (e : G.Edge) :
    Differentiable ℂ (sourceCoord B e) := by
  unfold sourceCoord
  fun_prop

theorem differentiable_targetCoord
    (B : RibbonBlueprint G) (e : G.Edge) :
    Differentiable ℂ (targetCoord B e) := by
  unfold targetCoord
  fun_prop

theorem sourceCoord_eq_openUnitSquareCoord
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : z ∈ PolygonalStripEnergyCells.domain B
      (B.rotationSystem.componentOf (G.source e))
      (⟨e, rfl⟩, .source)) :
    sourceCoord B e z =
      openUnitSquareCoord
        ⟨⟨(RibbonPlacement.intervalStart B (e, false) + z.im,
              -z.re),
            PolygonalStripEnergyCells.sourceSquare_mem B e hz⟩,
          PolygonalStripEnergyCells.sourcePoint_open B e hz⟩ := by
  apply Complex.ext <;>
    simp [sourceCoord, openUnitSquareCoord]

theorem targetCoord_eq_openUnitSquareCoord
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : z ∈ PolygonalStripEnergyCells.domain B
      (B.rotationSystem.componentOf (G.source e))
      (⟨e, rfl⟩, .target)) :
    targetCoord B e z =
      openUnitSquareCoord
        ⟨⟨(RibbonPlacement.intervalStart B (e, true) +
              (B.width e - z.im), z.re - 1),
            PolygonalStripEnergyCells.targetSquare_mem B e hz⟩,
          PolygonalStripEnergyCells.targetPoint_open B e hz⟩ := by
  apply Complex.ext <;>
    simp [targetCoord, openUnitSquareCoord] <;>
    ring

theorem middleCoord_eq_openBandCoord
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : z ∈ PolygonalStripEnergyCells.domain B
      (B.rotationSystem.componentOf (G.source e))
      (⟨e, rfl⟩, .middle)) :
    z =
      openBandCoord B e
        ⟨⟨(z.re, z.im),
            PolygonalStripEnergyCells.middleBand_mem B e hz⟩,
          PolygonalStripEnergyCells.middlePoint_open B e hz⟩ := by
  apply Complex.ext <;>
    simp [openBandCoord]

/-- The physical source collar is the inverse restricted square chart at
the holomorphic affine coordinate `sourceCoord`. -/
theorem sourceParameterization_eq_symm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c) {z : ℂ}
    (hz : z ∈ PolygonalStripEnergyCells.domain B c (e, .source)) :
    PolygonalStripEnergyCells.parameterization B c (e, .source) z =
      (PolygonalComponentStrictCharts.squareChart B c
        ⟨G.source e.1, e.property⟩).symm
          (sourceCoord B e.1 z) := by
  have hz' :
      z ∈ PolygonalStripEnergyCells.domain B
        (B.rotationSystem.componentOf (G.source e.1))
        (⟨e.1, rfl⟩, .source) := by
    simpa only [PolygonalStripEnergyCells.domain] using hz
  let p : OpenUnitSquareCell :=
    ⟨⟨(RibbonPlacement.intervalStart B (e.1, false) + z.im,
          -z.re),
        PolygonalStripEnergyCells.sourceSquare_mem B e.1 hz⟩,
      PolygonalStripEnergyCells.sourcePoint_open B e.1 hz⟩
  have hcoord :
      sourceCoord B e.1 z = openUnitSquareCoord p := by
    simpa only [p] using
      sourceCoord_eq_openUnitSquareCoord B e.1 hz'
  have htfull :
      sourceCoord B e.1 z ∈
        (PolygonalStrictCharts.squareChart B (G.source e.1)).target := by
    rw [hcoord, PolygonalStrictCharts.squareChart_target]
    exact ⟨p, rfl⟩
  have htcomp :
      sourceCoord B e.1 z ∈
        (PolygonalComponentStrictCharts.squareChart B c
          ⟨G.source e.1, e.property⟩).target := by
    rw [PolygonalComponentStrictCharts.squareChart_target]
    exact htfull
  apply Subtype.ext
  rw [PolygonalComponentStrictCharts.squareChart_symm
    B c ⟨G.source e.1, e.property⟩ htcomp]
  rw [hcoord,
    PolygonalStrictCharts.squareChart_symm_openUnitSquareCoord]
  exact PolygonalStripEnergyCells.parameterization_source_val
    B c e z hz

/-- The physical middle band is the inverse restricted band chart at `z`. -/
theorem middleParameterization_eq_symm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c) {z : ℂ}
    (hz : z ∈ PolygonalStripEnergyCells.domain B c (e, .middle)) :
    PolygonalStripEnergyCells.parameterization B c (e, .middle) z =
      (PolygonalComponentStrictCharts.bandChart B c e).symm z := by
  have hz' :
      z ∈ PolygonalStripEnergyCells.domain B
        (B.rotationSystem.componentOf (G.source e.1))
        (⟨e.1, rfl⟩, .middle) := by
    simpa only [PolygonalStripEnergyCells.domain] using hz
  let p : OpenBandRectangleCell B e.1 :=
    ⟨⟨(z.re, z.im),
        PolygonalStripEnergyCells.middleBand_mem B e.1 hz⟩,
      PolygonalStripEnergyCells.middlePoint_open B e.1 hz⟩
  have hcoord : z = openBandCoord B e.1 p := by
    simpa only [p] using middleCoord_eq_openBandCoord B e.1 hz'
  have htfull :
      z ∈ (PolygonalStrictCharts.bandChart B e.1).target := by
    rw [hcoord, PolygonalStrictCharts.bandChart_target]
    exact ⟨p, rfl⟩
  have htcomp :
      z ∈ (PolygonalComponentStrictCharts.bandChart B c e).target := by
    rw [PolygonalComponentStrictCharts.bandChart_target]
    exact htfull
  apply Subtype.ext
  rw [PolygonalComponentStrictCharts.bandChart_symm B c e htcomp]
  rw [hcoord, PolygonalStrictCharts.bandChart_symm_openBandCoord]
  exact PolygonalStripEnergyCells.parameterization_middle_val
    B c e z hz

/-- The physical target collar is the inverse restricted target-square
chart at the holomorphic affine coordinate `targetCoord`. -/
theorem targetParameterization_eq_symm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c) {z : ℂ}
    (hz : z ∈ PolygonalStripEnergyCells.domain B c (e, .target)) :
    PolygonalStripEnergyCells.parameterization B c (e, .target) z =
      (PolygonalComponentStrictCharts.squareChart B c
        ⟨G.target e.1,
          (B.rotationSystem.component_sound e.1).symm.trans
            e.property⟩).symm
          (targetCoord B e.1 z) := by
  have hz' :
      z ∈ PolygonalStripEnergyCells.domain B
        (B.rotationSystem.componentOf (G.source e.1))
        (⟨e.1, rfl⟩, .target) := by
    simpa only [PolygonalStripEnergyCells.domain] using hz
  let p : OpenUnitSquareCell :=
    ⟨⟨(RibbonPlacement.intervalStart B (e.1, true) +
          (B.width e.1 - z.im), z.re - 1),
        PolygonalStripEnergyCells.targetSquare_mem B e.1 hz⟩,
      PolygonalStripEnergyCells.targetPoint_open B e.1 hz⟩
  have hcoord :
      targetCoord B e.1 z = openUnitSquareCoord p := by
    simpa only [p] using
      targetCoord_eq_openUnitSquareCoord B e.1 hz'
  have htfull :
      targetCoord B e.1 z ∈
        (PolygonalStrictCharts.squareChart B (G.target e.1)).target := by
    rw [hcoord, PolygonalStrictCharts.squareChart_target]
    exact ⟨p, rfl⟩
  let ht :
      B.rotationSystem.componentOf (G.target e.1) = c :=
    (B.rotationSystem.component_sound e.1).symm.trans e.property
  have htcomp :
      targetCoord B e.1 z ∈
        (PolygonalComponentStrictCharts.squareChart B c
          ⟨G.target e.1, ht⟩).target := by
    rw [PolygonalComponentStrictCharts.squareChart_target]
    exact htfull
  apply Subtype.ext
  rw [PolygonalComponentStrictCharts.squareChart_symm
    B c ⟨G.target e.1, ht⟩ htcomp]
  rw [hcoord,
    PolygonalStrictCharts.squareChart_symm_openUnitSquareCoord]
  exact PolygonalStripEnergyCells.parameterization_target_val
    B c e z hz

end PolygonalStripHolomorphicCoordinates
end SdpBounds
