import SdpBounds.Proofs.ComponentSphereCentering
import SdpBounds.Proofs.ContinuousRibbonAssembly

/-!
# Zero-energy ribbon data from componentwise constants

A unit vector assignment which is constant across every graph edge extends
to constant maps on all vertex squares and edge bands.  This file packages
that elementary construction in the exact analytic interface consumed by
the SDP proof.
-/

open scoped BigOperators RealInnerProductSpace unitInterval

namespace SdpBounds
namespace ConstantRibbonAssembly

open Multigraph MeasureTheory

abbrev SphereTarget := GeometricAssembly.SphereTarget

variable {G : Multigraph}

noncomputable def squares
    (F : G.Vertex → SphereTarget)
    (hunit : ∀ v, normSq (F v) = 1) :
    ContinuousCellAssembly.AmbientSquareData G SphereTarget where
  F := fun v _ => F v
  Dx := fun _ _ => 0
  Dy := fun _ _ => 0
  F_continuous := fun _ => continuous_const
  Dx_continuous := fun _ => continuous_const
  Dy_continuous := fun _ => continuous_const
  unit := fun v _ _ _ _ => hunit v
  hasDeriv₁ := fun _ _ _ => hasDerivAt_const _ _
  hasDeriv₂ := fun _ _ _ => hasDerivAt_const _ _

noncomputable def bands
    (B : RibbonBlueprint G)
    (F : G.Vertex → SphereTarget) :
    ContinuousCellAssembly.AmbientRectangleData
      G SphereTarget B where
  F := fun e _ => F (G.source e)
  V := fun _ _ => 0
  F_continuous := fun _ => continuous_const
  V_continuous := fun _ => continuous_const
  hasDeriv₁ := fun _ _ _ => hasDerivAt_const _ _

theorem square_average
    (F : G.Vertex → SphereTarget)
    (hunit : ∀ v, normSq (F v) = 1)
    (v : G.Vertex) :
    VertexSquareAssembly.Data.average
        (squares F hunit).toVertexSquareData v = F v := by
  unfold VertexSquareAssembly.Data.average
  simp only [ContinuousCellAssembly.AmbientSquareData.toVertexSquareData,
    ContinuousCellAssembly.AmbientSquareData.toSquareData,
    ContinuousCellAssembly.SquareData.toVertexSquareData, squares]
  rw [integral_const, probReal_univ, one_smul]

theorem square_collarAverage
    (B : RibbonBlueprint G)
    (F : G.Vertex → SphereTarget)
    (hunit : ∀ v, normSq (F v) = 1)
    (d : G.Dart) :
    VertexSquareAssembly.Data.collarAverage B
        (squares F hunit).toVertexSquareData d =
      F (G.dartVertex d) := by
  unfold VertexSquareAssembly.Data.collarAverage
  simp only [ContinuousCellAssembly.AmbientSquareData.toVertexSquareData,
    ContinuousCellAssembly.AmbientSquareData.toSquareData,
    ContinuousCellAssembly.SquareData.toVertexSquareData, squares]
  apply setAverage_const
  · intro hzero
    have hreal :=
      UnitRibbonCollars.squareMeasure_real_unitCollarRegion B d
    have hzeroReal :
        SquareEstimate.squareMeasure.real
          (UnitRibbonCollars.unitCollarRegion B d) = 0 := by
      simp only [Measure.real, hzero, ENNReal.toReal_zero]
    rw [hzeroReal] at hreal
    nlinarith [B.width_pos d.1]
  · exact measure_ne_top _ _

theorem band_collarAverage
    (B : RibbonBlueprint G)
    (F : G.Vertex → SphereTarget) (d : G.Dart) :
    AveragedBandAssembly.ScaledData.collarAverage
        (bands B F).toRectangleBandData.toScaledData d =
      F (G.source d.1) := by
  rcases d with ⟨e, b⟩
  cases b
  · unfold AveragedBandAssembly.ScaledData.collarAverage
      AveragedBandAssembly.ScaledData.leftAverage
      RectangleBandAssembly.Data.toScaledData
      RectangleBandAssembly.Data.H
      CrossSectionAveraging.crossSection
    simp only [ContinuousCellAssembly.AmbientRectangleData.toRectangleBandData,
      ContinuousCellAssembly.AmbientRectangleData.toRectangleData,
      ContinuousCellAssembly.RectangleData.toRectangleBandData, bands]
    rw [integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul]
  · unfold AveragedBandAssembly.ScaledData.collarAverage
      AveragedBandAssembly.ScaledData.rightAverage
      RectangleBandAssembly.Data.toScaledData
      RectangleBandAssembly.Data.H
      CrossSectionAveraging.crossSection
    simp only [ContinuousCellAssembly.AmbientRectangleData.toRectangleBandData,
      ContinuousCellAssembly.AmbientRectangleData.toRectangleData,
      ContinuousCellAssembly.RectangleData.toRectangleBandData, bands]
    rw [integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul]

theorem squareEnergy_zero
    (F : G.Vertex → SphereTarget)
    (hunit : ∀ v, normSq (F v) = 1)
    (v : G.Vertex) :
    VertexSquareAssembly.Data.squareEnergy
        (squares F hunit).toVertexSquareData v = 0 := by
  unfold VertexSquareAssembly.Data.squareEnergy
  simp [ContinuousCellAssembly.AmbientSquareData.toVertexSquareData,
    ContinuousCellAssembly.AmbientSquareData.toSquareData,
    ContinuousCellAssembly.SquareData.toVertexSquareData, squares,
    normSq]

theorem bandEnergy_zero
    (B : RibbonBlueprint G)
    (F : G.Vertex → SphereTarget) (e : G.Edge) :
    (bands B F).toRectangleBandData.bandEnergy e = 0 := by
  unfold RectangleBandAssembly.Data.bandEnergy
  simp [ContinuousCellAssembly.AmbientRectangleData.toRectangleBandData,
    ContinuousCellAssembly.AmbientRectangleData.toRectangleData,
    ContinuousCellAssembly.RectangleData.toRectangleBandData, bands,
    normSq]

/-- Componentwise-constant centered unit vectors give zero-energy ribbon
assembly data. -/
noncomputable def data
    (g : ℕ) (B : RibbonBlueprint G)
    (F : G.Vertex → SphereTarget)
    (hunit : ∀ v, normSq (F v) = 1)
    (hcenter : ∑ v, F v = 0)
    (hedge : ∀ e, F (G.source e) = F (G.target e)) :
    ContinuousRibbonAssembly.Data G g B where
  squares :=
    squares F hunit
  bands := bands B F
  collar_compatibility := by
    intro d
    rw [square_collarAverage B F hunit, band_collarAverage]
    rcases d with ⟨e, b⟩
    cases b
    · rfl
    · exact (hedge e).symm
  center := by
    simpa only [square_average F hunit] using hcenter
  squareEnergy_bound := by
    simp only [squareEnergy_zero F hunit, Finset.sum_const_zero]
    positivity
  bandEnergy_bound := by
    simp only [bandEnergy_zero, Finset.sum_const_zero]
    positivity

/-- Entirely constant realization in the absence of a component containing
strictly more than half of the vertices. -/
theorem nonempty_data_of_components_le_half
    [Nonempty G.Vertex]
    (g : ℕ) (B : RibbonBlueprint G)
    (hsmall :
      ∀ c : B.rotationSystem.Component,
        2 * ComponentSphereCentering.componentSize
            B.rotationSystem c ≤
          Fintype.card G.Vertex) :
    Nonempty (ContinuousRibbonAssembly.Data G g B) := by
  let R := B.rotationSystem
  have hedge_of_component
      (F : G.Vertex → SphereTarget)
      (hcomponent :
        ∀ u v, R.componentOf u = R.componentOf v →
          F u = F v) :
      ∀ e, F (G.source e) = F (G.target e) := by
    intro e
    exact hcomponent _ _ (R.component_sound e)
  by_cases heq :
      ∃ c : R.Component,
        2 * ComponentSphereCentering.componentSize R c =
          Fintype.card G.Vertex
  · obtain ⟨c, hc⟩ := heq
    obtain ⟨F, hunit, hcenter, hcomponent⟩ :=
      ComponentSphereCentering.exists_centered_unitMap_of_component_eq_half
        R c hc
    exact ⟨data g B F hunit hcenter
      (hedge_of_component F hcomponent)⟩
  · have hlt :
        ∀ c : R.Component,
          2 * ComponentSphereCentering.componentSize R c <
            Fintype.card G.Vertex := by
      intro c
      exact lt_of_le_of_ne (hsmall c) (by
        intro h
        exact heq ⟨c, h⟩)
    obtain ⟨F, hunit, hcenter, hcomponent⟩ :=
      ComponentSphereCentering.exists_centered_unitMap_of_components_lt_half
        R hlt
    exact ⟨data g B F hunit hcenter
      (hedge_of_component F hcomponent)⟩

end ConstantRibbonAssembly
end SdpBounds
