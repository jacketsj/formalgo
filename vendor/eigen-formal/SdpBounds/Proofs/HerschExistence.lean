import SdpBounds.Proofs.HerschCoercivity
import SdpBounds.Proofs.HerschCritical

/-!
# Hersch centering

The atomless probability measure is centered by minimizing the explicit
integrated logarithmic potential.  Boundary coercivity puts the minimizer
strictly inside the unit ball, where the derivative computation applies.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The minimization step in Hersch centering, parameterized by the exact
boundary-coercivity fact it consumes. -/
private theorem exists_centering_parameter_of_boundary
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    (hcoercive :
      ∃ R < (1 : ℝ), ∀ a : E, R < ‖a‖ → ‖a‖ < 1 →
        0 < integratedPotential μ a) :
    ∃ a : E, normSq a < 1 ∧
      (∫ x, transform a x ∂μ) = 0 := by
  obtain ⟨R, hR, hboundary⟩ :=
    hcoercive
  let B : ℝ := max 0 R
  have hB0 : 0 ≤ B := le_max_left _ _
  have hB1 : B < 1 := by
    dsimp only [B]
    rw [max_lt_iff]
    exact ⟨by norm_num, hR⟩
  let ρ : ℝ := (B + 1) / 2
  have hBρ : B < ρ := by
    dsimp only [ρ]
    linarith
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt hB0 hBρ
  let K : Set E := closedBall 0 ρ
  have hKcompact : IsCompact K := isCompact_closedBall (0 : E) ρ
  have hKne : K.Nonempty := by
    exact (nonempty_closedBall.mpr hρ0.le)
  have hcont : ContinuousOn (integratedPotential μ) K := by
    intro a haK
    have haNorm : ‖a‖ ≤ ρ := by
      simpa only [K, mem_closedBall, dist_zero_right] using haK
    have ha : normSq a < 1 := by
      rw [normSq]
      nlinarith [norm_nonneg a]
    exact (hasFDerivAt_integratedPotential μ ha hμsphere).continuousAt.continuousWithinAt
  obtain ⟨a, haK, hmin⟩ :=
    hKcompact.exists_isMinOn hKne hcont
  have hzeroK : (0 : E) ∈ K := by
    simp only [K, mem_closedBall, dist_self]
    exact hρ0.le
  have hminZero : integratedPotential μ a ≤ 0 := by
    have h := (isMinOn_iff.mp hmin) 0 hzeroK
    simpa only [integratedPotential_zero] using h
  have haNormLe : ‖a‖ ≤ ρ := by
    simpa only [K, mem_closedBall, dist_zero_right] using haK
  have haNormLt : ‖a‖ < ρ := by
    apply lt_of_le_of_ne haNormLe
    intro heq
    have haNormEq : ‖a‖ = ρ := heq
    have hRa : R < ‖a‖ := by
      have hRB : R ≤ B := le_max_right _ _
      rw [haNormEq]
      exact hRB.trans_lt hBρ
    have ha1 : ‖a‖ < 1 := by
      rw [haNormEq]
      exact hρ1
    linarith [hboundary a hRa ha1]
  have ha : normSq a < 1 := by
    rw [normSq]
    nlinarith [norm_nonneg a]
  have haBall : a ∈ ball (0 : E) ρ := by
    simpa only [mem_ball, dist_zero_right] using haNormLt
  have hlocal : IsLocalMin (integratedPotential μ) a :=
    hmin.isLocalMin (closedBall_mem_nhds_of_mem haBall)
  exact ⟨a, ha,
    integral_transform_eq_zero_of_isLocalMin μ ha hμsphere hlocal⟩

/-- Hersch's centering lemma for an atomless probability measure on a
finite-dimensional Euclidean unit sphere. -/
theorem exists_centering_parameter
    (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    ∃ a : E, normSq a < 1 ∧
      (∫ x, transform a x ∂μ) = 0 :=
  exists_centering_parameter_of_boundary μ hμsphere
    (exists_uniform_boundary_lower μ hμsphere)

/-- Sharp Hersch centering: atomlessness can be replaced by the necessary
condition that no point has half the probability mass. -/
theorem exists_centering_parameter_of_noHalfAtoms
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : HasNoHalfAtom μ)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    ∃ a : E, normSq a < 1 ∧
      (∫ x, transform a x ∂μ) = 0 :=
  exists_centering_parameter_of_boundary μ hμsphere
    (exists_uniform_boundary_lower_of_noHalfAtoms μ hμ hμsphere)

end SdpBounds.Hersch
