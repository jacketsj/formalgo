import SdpBounds.Proofs.AverageDifference
import SdpBounds.Proofs.LineEstimate

/-!
# The one-dimensional band-average estimate

After averaging across the width of a collar--band--collar rectangle, its two
end-collar averages are averages of a single function `H` on two probability
measures along the long coordinate.  Every pair of long-coordinate values is
controlled by the full derivative energy, so double Jensen gives the desired
bound.  Rescaling a physical interval of length `L` to `[0,1]` turns the
right-hand side into `L` times physical energy; in the paper `L = 3/2`.
-/

open scoped unitInterval

namespace SdpBounds
namespace BandEstimate

open Multigraph MeasureTheory
open AverageDifference LineEstimate

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Difference of any two probability averages of a one-dimensional map is
bounded by the full derivative energy on `[0,1]`. -/
theorem normSq_average_sub_average_le_derivativeEnergy
    (μ ν : Measure unitInterval)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H D : unitInterval → E)
    (hHμ : Integrable H μ) (hHν : Integrable H ν)
    (hpairSq :
      Integrable
        (fun p : unitInterval × unitInterval =>
          normSq (H p.1 - H p.2)) (μ.prod ν))
    (hD : Integrable D)
    (hDsq : Integrable (fun r => normSq (D r)))
    (hFTC : ∀ s t,
      H t - H s =
        ∫ r, orientedRestriction D s t r) :
    normSq ((∫ s, H s ∂μ) - ∫ t, H t ∂ν) ≤
      ∫ r, normSq (D r) := by
  apply normSq_integral_sub_integral_le_const
    μ ν H H hHμ hHν hpairSq
  intro s t
  exact normSq_sub_le_integral_normSq
    H D t s hD hDsq (hFTC t s)

/-- The final physical scaling used in equation (8). -/
theorem width_mul_normSq_le_three_halves
    {width rectangleEnergy scaledDerivativeEnergy : ℝ}
    {q₀ q₁ : E}
    (hwidth : 0 ≤ width)
    (hav :
      normSq (q₀ - q₁) ≤ scaledDerivativeEnergy)
    (hscale :
      width * scaledDerivativeEnergy ≤
        (3 / 2 : ℝ) * rectangleEnergy) :
    width * normSq (q₀ - q₁) ≤
      (3 / 2 : ℝ) * rectangleEnergy :=
  (mul_le_mul_of_nonneg_left hav hwidth).trans hscale

end BandEstimate
end SdpBounds
