import SdpBounds.Proofs.HerschExistence
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Hersch centering for an atomless cloud plus one atom

In the dominant-component branch, the nonconstant sphere map is used only
on that component.  All remaining components receive one common constant
unit vector.  Their total mass is a single atom strictly below one half,
which is exactly the sharp hypothesis proved in `HerschCoercivity`.
-/

open scoped ENNReal RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The probability measure consisting of `m` copies of an atomless
probability cloud and `k` copies of a single atom. -/
noncomputable def atomlessPlusAtom
    (μ : Measure E) (m k : ℕ) (z₀ : E) :
    Measure E :=
  ((m + k : ℕ) : ENNReal)⁻¹ •
    ((m : ENNReal) • μ + (k : ENNReal) • Measure.dirac z₀)

theorem atomlessPlusAtom_univ
    (μ : Measure E) [IsProbabilityMeasure μ]
    {m k : ℕ} (hm : 0 < m)
    (z₀ : E) :
    atomlessPlusAtom μ m k z₀ Set.univ = 1 := by
  unfold atomlessPlusAtom
  rw [Measure.smul_apply, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply,
    measure_univ, Measure.dirac_apply' _ MeasurableSet.univ]
  rw [Set.indicator_of_mem (Set.mem_univ z₀)]
  simp only [Pi.one_apply,
    smul_eq_mul, mul_one]
  have hn : ((m + k : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left hm k).ne'
  convert ENNReal.inv_mul_cancel hn
      (ENNReal.natCast_ne_top (m + k)) using 1 <;> norm_num

/-- Exact singleton mass of the atomless-plus-atom probability. -/
theorem atomlessPlusAtom_singleton_real
    (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ]
    [DecidableEq E]
    {m k : ℕ} (hm : 0 < m)
    (z₀ z : E) :
    (atomlessPlusAtom μ m k z₀).real ({z} : Set E) =
      if z₀ = z then (k : ℝ) / (m + k : ℕ) else 0 := by
  have hdirac :
      Measure.dirac z₀ ({z} : Set E) =
        if z₀ = z then 1 else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton z)]
    by_cases hz : z₀ = z <;> simp [hz]
  unfold atomlessPlusAtom
  simp only [Measure.real, Measure.smul_apply,
    Measure.add_apply,
    measure_singleton, hdirac, smul_eq_mul,
    mul_zero, zero_add]
  split_ifs with hz
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
    rw [inv_mul_eq_div]
    simp only [mul_one]
  · simp

/-- The mixed measure is a probability measure when the atomless part has
positive multiplicity. -/
noncomputable instance atomlessPlusAtom_isProbability
    (μ : Measure E) [IsProbabilityMeasure μ]
    (m k : ℕ) [NeZero m] (z₀ : E) :
    IsProbabilityMeasure (atomlessPlusAtom μ m k z₀) := by
  constructor
  exact atomlessPlusAtom_univ μ (Nat.pos_of_neZero m) z₀

/-- Sharp Hersch centering for an atomless probability cloud of
multiplicity `m` and one atom of multiplicity `k < m`.  The last equality
has had the harmless probability normalization cleared, so it is ready for
the finite sum of square averages. -/
theorem exists_centering_parameter_atomless_plus_atom
    (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ]
    (m k : ℕ) (hm : 0 < m) (hk : k < m)
    (z₀ : E) (hz₀ : normSq z₀ = 1)
    (hμsphere : ∀ᵐ z ∂μ, normSq z = 1) :
    ∃ a : E, normSq a < 1 ∧
      (∀ᵐ z ∂μ, normSq (transform a z) = 1) ∧
      normSq (transform a z₀) = 1 ∧
      (m : ℝ) • (∫ z, transform a z ∂μ) +
        (k : ℝ) • transform a z₀ = 0 := by
  letI : DecidableEq E := Classical.decEq E
  let ν : Measure E := atomlessPlusAtom μ m k z₀
  letI : NeZero m := ⟨hm.ne'⟩
  letI : IsProbabilityMeasure ν :=
    atomlessPlusAtom_isProbability μ m k z₀
  have hnohalf : HasNoHalfAtom ν := by
    intro z
    rw [show ν.real ({z} : Set E) =
        if z₀ = z then (k : ℝ) / (m + k : ℕ) else 0 by
      exact atomlessPlusAtom_singleton_real μ hm z₀ z]
    split_ifs
    · have hden : (0 : ℝ) < (m + k : ℕ) := by
        exact_mod_cast Nat.add_pos_left hm k
      have hkR : (2 * k : ℝ) < (m + k : ℕ) := by
        exact_mod_cast (by omega : 2 * k < m + k)
      rw [div_lt_iff₀ hden]
      nlinarith
    · norm_num
  have hνsphere : ∀ᵐ z ∂ν, normSq z = 1 := by
    unfold ν atomlessPlusAtom
    apply Measure.ae_smul_measure
    rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure hμsphere _
    · apply Measure.ae_smul_measure
      apply (ae_dirac_iff (by
        exact (isClosed_eq (by
          unfold normSq
          fun_prop) continuous_const).measurableSet)).2
      exact hz₀
  obtain ⟨a, ha, hcenter⟩ :=
    exists_centering_parameter_of_noHalfAtoms ν hnohalf hνsphere
  have hunitμ :
      ∀ᵐ z ∂μ, normSq (transform a z) = 1 := by
    filter_upwards [hμsphere] with z hz
    exact normSq_transform ha hz
  have hunit₀ : normSq (transform a z₀) = 1 :=
    normSq_transform ha hz₀
  have hIntμ : Integrable (fun z => transform a z) μ :=
    transform_integrable μ ha hμsphere
  have hIntDirac :
      Integrable (fun z => transform a z) (Measure.dirac z₀) :=
    integrable_dirac (by simp)
  have hcenter' :
      (((m + k : ℕ) : ENNReal)⁻¹).toReal •
          ((m : ℝ) • (∫ z, transform a z ∂μ) +
            (k : ℝ) • transform a z₀) = 0 := by
    rw [← hcenter]
    unfold ν atomlessPlusAtom
    rw [integral_smul_measure, integral_add_measure,
      integral_smul_measure, integral_smul_measure,
      integral_dirac]
    · simp only [ENNReal.toReal_natCast]
    · exact hIntμ.smul_measure (ENNReal.natCast_ne_top m)
    · exact hIntDirac.smul_measure (ENNReal.natCast_ne_top k)
  have hcoeff :
      (((m + k : ℕ) : ENNReal)⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    constructor
    · exact ENNReal.inv_ne_zero.mpr (by simp)
    · exact ENNReal.inv_ne_top.mpr (by
        exact_mod_cast (Nat.add_pos_left hm k).ne')
  exact ⟨a, ha, hunitμ, hunit₀,
    (smul_eq_zero.mp hcenter').resolve_left hcoeff⟩

end SdpBounds.Hersch
