import SdpBounds.Proofs.HerschExistence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn

/-!
# Hersch centering for a finite weighted cloud

The disconnected ribbon argument sometimes starts with one unit vector per
graph component.  This file specializes the sharp no-half-atom Hersch
theorem to a finite list, retaining the exact finite centering identity.
-/

open scoped BigOperators ENNReal RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uniform probability measure on a nonempty finite type. -/
noncomputable def finiteUniformMeasure
    (α : Type*) [MeasurableSpace α] [Fintype α] [Nonempty α] :
    Measure α :=
  uniformOn Set.univ

noncomputable instance finiteUniformMeasure_isProbability
    (α : Type*) [MeasurableSpace α] [Fintype α] [Nonempty α] :
    IsProbabilityMeasure (finiteUniformMeasure α) := by
  unfold finiteUniformMeasure
  infer_instance

theorem finiteUniformMeasure_apply
    (α : Type*) [MeasurableSpace α] [Fintype α] [Nonempty α]
    (s : Set α) :
    finiteUniformMeasure α s =
      Measure.count s / Fintype.card α := by
  exact uniformOn_univ

/-- Push the uniform measure on a finite type through a measurable map. -/
noncomputable def finiteCloudMeasure
    (α : Type*) [MeasurableSpace α] [Fintype α] [Nonempty α]
    (φ : α → E) :
    Measure E :=
  (finiteUniformMeasure α).map φ

theorem finiteCloudMeasure_singleton_real
    (α : Type*) [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α]
    (φ : α → E) (hφ : Measurable φ) (z : E) :
    (finiteCloudMeasure α φ).real ({z} : Set E) =
      (Set.ncard {i : α | φ i = z} : ℝ) /
        Fintype.card α := by
  rw [finiteCloudMeasure, Measure.real,
    Measure.map_apply hφ (measurableSet_singleton z)]
  rw [finiteUniformMeasure_apply]
  have hpre :
      φ ⁻¹' ({z} : Set E) = {i : α | φ i = z} := by
    ext i
    simp only [Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_setOf_eq]
  rw [hpre]
  let hfin : Set.Finite {i : α | φ i = z} := Set.toFinite _
  rw [Measure.count_apply_finite _ hfin]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast,
    Set.ncard_eq_toFinset_card _ hfin]

/-- A finite unit-sphere cloud is Hersch-centered whenever no fibre of the
initial placement contains half of the indices. -/
theorem exists_centering_parameter_finite
    (α : Type*) [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α]
    (φ : α → E)
    (hφ : Measurable φ)
    (hunit : ∀ i, normSq (φ i) = 1)
    (hhalf :
      ∀ z : E,
        2 * Set.ncard {i : α | φ i = z} <
          Fintype.card α) :
    ∃ a : E, normSq a < 1 ∧
      (∀ i, normSq (transform a (φ i)) = 1) ∧
      (∑ i, transform a (φ i)) = 0 := by
  let μ : Measure E := finiteCloudMeasure α φ
  letI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map hφ.aemeasurable
  have hnohalf : HasNoHalfAtom μ := by
    intro z
    rw [show μ.real ({z} : Set E) =
        (Set.ncard {i : α | φ i = z} : ℝ) /
          Fintype.card α by
      exact finiteCloudMeasure_singleton_real α φ hφ z]
    have hn : (0 : ℝ) < Fintype.card α := by
      exact_mod_cast Fintype.card_pos
    have hz := hhalf z
    rw [div_lt_iff₀ hn]
    have hzR :
        2 * (Set.ncard {i : α | φ i = z} : ℝ) <
          (Fintype.card α : ℝ) := by
      exact_mod_cast hz
    nlinarith
  have hsphere : ∀ᵐ x ∂μ, normSq x = 1 := by
    rw [show μ = (finiteUniformMeasure α).map φ by rfl]
    apply (ae_map_iff hφ.aemeasurable
      (by
        exact (isClosed_eq (by
          unfold normSq
          fun_prop) continuous_const).measurableSet)).2
    exact Filter.Eventually.of_forall hunit
  obtain ⟨a, ha, hcenter⟩ :=
    exists_centering_parameter_of_noHalfAtoms μ hnohalf hsphere
  have htrans :
      Integrable (fun z => transform a z) μ :=
    transform_integrable μ ha hsphere
  have hpull :
      (∫ z, transform a z ∂μ) =
        ∫ i, transform a (φ i) ∂finiteUniformMeasure α := by
    exact integral_map hφ.aemeasurable
      htrans.aestronglyMeasurable
  have huniform :
      (∫ i, transform a (φ i) ∂finiteUniformMeasure α) =
        (Fintype.card α : ℝ)⁻¹ •
          ∑ i, transform a (φ i) := by
    rw [show finiteUniformMeasure α =
        (Fintype.card α : ℝ≥0∞)⁻¹ •
          (Measure.count : Measure α) by
      ext s hs
      rw [finiteUniformMeasure_apply]
      simp only [Measure.smul_apply, smul_eq_mul]
      rw [div_eq_mul_inv, mul_comm]]
    rw [MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_count]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine ⟨a, ha, fun i => normSq_transform ha (hunit i), ?_⟩
  have hscaled :
      (Fintype.card α : ℝ)⁻¹ •
          ∑ i, transform a (φ i) = 0 := by
    rw [← huniform, ← hpull]
    exact hcenter
  have hn : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  exact (smul_eq_zero.mp hscaled).resolve_left (inv_ne_zero hn)

end SdpBounds.Hersch
