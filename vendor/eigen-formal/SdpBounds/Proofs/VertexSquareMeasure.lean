import SdpBounds.Proofs.SquareEstimate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# The measure carried by the vertex squares

Hersch centering is applied to the measure which is polygonal area on every
vertex square and zero elsewhere.  This file defines its normalized version
from measurable injective square parameterizations, proves that it is an
atomless probability measure, and expands its Bochner integral as the
finite sum of square integrals.
-/

open scoped BigOperators ENNReal unitInterval

namespace SdpBounds
namespace VertexSquareMeasure

open MeasureTheory

variable {G : Multigraph}
variable {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Measurable parameterizations of the vertex squares in a common ambient
measurable surface, with null point-fibres.  This is the exact condition
needed for atomlessness.  It permits the boundary identifications of a
literal polygonal quotient, while ruling out any positive-area collapse. -/
structure Charts (G : Multigraph) (X : Type*) [MeasurableSpace X] where
  toFun : G.Vertex → (unitInterval × unitInterval) → X
  measurable : ∀ v, Measurable (toFun v)
  null_fibre :
    ∀ (v : G.Vertex) (x : X),
      SquareEstimate.squareMeasure
        (toFun v ⁻¹' ({x} : Set X)) = 0

namespace Charts

/-- Unnormalized area carried by all vertex squares.  Its total mass is
exactly `|V|`. -/
noncomputable def squareSumMeasure
    (C : Charts G X) : Measure X :=
  ∑ v, SquareEstimate.squareMeasure.map (C.toFun v)

/-- Probability normalization of the area carried by the vertex squares. -/
noncomputable def normalizedMeasure
    (C : Charts G X) : Measure X :=
  ((Fintype.card G.Vertex : ENNReal)⁻¹) • C.squareSumMeasure

private theorem noAtoms_map_of_null_fibres
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β]
    (μ : Measure α)
    (f : α → β) (hf : Measurable f)
    (hnull : ∀ y, μ (f ⁻¹' ({y} : Set β)) = 0) :
    NoAtoms (μ.map f) := by
  constructor
  intro y
  rw [Measure.map_apply hf (measurableSet_singleton y)]
  exact hnull y

theorem squareSumMeasure_noAtoms
    (C : Charts G X) :
    NoAtoms C.squareSumMeasure := by
  constructor
  intro x
  classical
  unfold squareSumMeasure
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro v _
  letI : NoAtoms
      (SquareEstimate.squareMeasure.map (C.toFun v)) :=
    noAtoms_map_of_null_fibres SquareEstimate.squareMeasure
      (C.toFun v) (C.measurable v) (C.null_fibre v)
  exact measure_singleton x

noncomputable instance normalizedMeasure_noAtoms
    (C : Charts G X) :
    NoAtoms C.normalizedMeasure := by
  constructor
  intro x
  simp only [normalizedMeasure, Measure.smul_apply,
    MeasurableSet.singleton]
  letI : NoAtoms C.squareSumMeasure := C.squareSumMeasure_noAtoms
  rw [measure_singleton, smul_zero]

theorem squareSumMeasure_univ
    (C : Charts G X) :
    C.squareSumMeasure Set.univ =
      Fintype.card G.Vertex := by
  classical
  unfold squareSumMeasure
  rw [Measure.finsetSum_apply]
  calc
    (∑ v, (SquareEstimate.squareMeasure.map (C.toFun v)) Set.univ) =
        ∑ _v : G.Vertex, (1 : ENNReal) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Measure.map_apply (C.measurable v) MeasurableSet.univ]
      simp
    _ = Fintype.card G.Vertex := by simp

noncomputable instance normalizedMeasure_isProbability
    [Nonempty G.Vertex] (C : Charts G X) :
    IsProbabilityMeasure C.normalizedMeasure := by
  constructor
  rw [normalizedMeasure, Measure.smul_apply,
    C.squareSumMeasure_univ]
  exact ENNReal.inv_mul_cancel
    (by
      exact_mod_cast
        (Fintype.card_ne_zero : Fintype.card G.Vertex ≠ 0))
    (by simp)

theorem integrable_squareSumMeasure_iff
    (C : Charts G X) (F : X → E) :
    Integrable F C.squareSumMeasure ↔
      ∀ v, Integrable F
        (SquareEstimate.squareMeasure.map (C.toFun v)) := by
  classical
  unfold squareSumMeasure
  simpa only [Finset.mem_univ, forall_const] using
    (integrable_finsetSum_measure
      (f := F)
      (μ := fun v =>
        SquareEstimate.squareMeasure.map (C.toFun v))
      (s := Finset.univ))

/-- Integration over the unnormalized square-supported measure is the sum of
the integrals over the square parameterizations. -/
theorem integral_squareSumMeasure
    (C : Charts G X) (F : X → E)
    (hF : ∀ v, Integrable F
      (SquareEstimate.squareMeasure.map (C.toFun v))) :
    (∫ x, F x ∂C.squareSumMeasure) =
      ∑ v, ∫ p, F (C.toFun v p)
        ∂SquareEstimate.squareMeasure := by
  classical
  unfold squareSumMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro v _
    exact integral_map (C.measurable v).aemeasurable
      (hF v).aestronglyMeasurable
  · exact fun v _ => hF v

/-- Exact normalized integral formula. -/
theorem integral_normalizedMeasure
    (C : Charts G X) (F : X → E)
    (hF : ∀ v, Integrable F
      (SquareEstimate.squareMeasure.map (C.toFun v))) :
    (∫ x, F x ∂C.normalizedMeasure) =
      ((Fintype.card G.Vertex : ENNReal)⁻¹).toReal •
        ∑ v, ∫ p, F (C.toFun v p)
          ∂SquareEstimate.squareMeasure := by
  rw [normalizedMeasure, integral_smul_measure,
    integral_squareSumMeasure C F hF]

/-- A zero normalized surface mean is exactly the finite centering identity
for the vertex-square averages. -/
theorem sum_squareIntegrals_eq_zero_of_integral_eq_zero
    [Nonempty G.Vertex]
    (C : Charts G X) (F : X → E)
    (hF : ∀ v, Integrable F
      (SquareEstimate.squareMeasure.map (C.toFun v)))
    (hzero : (∫ x, F x ∂C.normalizedMeasure) = 0) :
    (∑ v, ∫ p, F (C.toFun v p)
      ∂SquareEstimate.squareMeasure) = 0 := by
  rw [integral_normalizedMeasure C F hF] at hzero
  have hcard : (Fintype.card G.Vertex : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcoeff :
      ((Fintype.card G.Vertex : ENNReal)⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨ENNReal.inv_ne_zero.mpr (by simp), ENNReal.inv_ne_top.mpr hcard⟩
  exact (smul_eq_zero.mp hzero).resolve_left hcoeff

end Charts
end VertexSquareMeasure
end SdpBounds
