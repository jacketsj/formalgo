import SdpBounds.Proofs.HerschIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The critical-point conclusion in Hersch centering

Once the integrated potential has an interior local minimum, its derivative
vanishes.  The exact derivative calculation from the preceding files then
gives the zero barycenter.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_transform_eq_zero_of_isLocalMin
    (μ : Measure E) [IsFiniteMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    (hmin : IsLocalMin (integratedPotential μ) a) :
    (∫ x, transform a x ∂μ) = 0 := by
  have hderiv :
      (∫ x, pointPotentialDeriv a x ∂μ) = 0 :=
    hmin.hasFDerivAt_eq_zero
      (hasFDerivAt_integratedPotential μ ha hμsphere)
  exact integral_transform_eq_zero_of_deriv_eq_zero
    μ ha hμsphere hderiv

end SdpBounds.Hersch
