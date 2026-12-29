import SdpBounds.Proofs.HerschPotential

/-!
# Pointwise lower bounds for Hersch coercivity

These are the two pointwise estimates used in the boundary-coercivity
argument.  The first is valid everywhere on the sphere; the second is the
stronger estimate away from a small cap around the antipode.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_one_sub_norm_le_norm_add
    {a x : E} (hx : ‖x‖ = 1) :
    1 - ‖a‖ ≤ ‖x + a‖ := by
  have htri : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
    calc
      ‖x‖ = ‖(x + a) - a‖ := by
        congr 1
        abel
      _ ≤ ‖x + a‖ + ‖a‖ := norm_sub_le _ _
  linarith

/-- The global lower estimate used on the exceptional spherical cap. -/
theorem pointPotential_global_lower
    {a x : E} (ha : normSq a < 1) (hx : normSq x = 1) :
    2 * Real.log (1 - ‖a‖) - Real.log (1 - normSq a) ≤
      pointPotential a x := by
  have haNorm : ‖a‖ < 1 := by
    change ‖a‖ ^ 2 < 1 at ha
    nlinarith [norm_nonneg a]
  have hxNorm : ‖x‖ = 1 := by
    change ‖x‖ ^ 2 = 1 at hx
    nlinarith [norm_nonneg x]
  have hlower : 1 - ‖a‖ ≤ ‖x + a‖ :=
    norm_one_sub_norm_le_norm_add hxNorm
  have hsquare :
      (1 - ‖a‖) ^ 2 ≤ normSq (x + a) := by
    dsimp only [normSq]
    nlinarith [norm_nonneg (x + a)]
  have hpos : 0 < (1 - ‖a‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr haNorm)
  have hlog :=
    Real.log_le_log hpos hsquare
  rw [Real.log_pow] at hlog
  rw [pointPotential, denom_eq_normSq_add a x hx]
  norm_num at hlog
  linarith

/-- Away from the antipodal cap, a fixed positive lower bound on the
numerator gives the growing half of the Hersch potential. -/
theorem pointPotential_away_lower
    {a x : E} (ha : normSq a < 1) (hx : normSq x = 1)
    {ε : ℝ} (hε : 0 < ε) (haway : ε ≤ ‖x + a‖) :
    2 * Real.log ε - Real.log (1 - normSq a) ≤
      pointPotential a x := by
  have hsquare : ε ^ 2 ≤ normSq (x + a) := by
    dsimp only [normSq]
    nlinarith [norm_nonneg (x + a)]
  have hlog := Real.log_le_log (sq_pos_of_pos hε) hsquare
  rw [Real.log_pow] at hlog
  rw [pointPotential, denom_eq_normSq_add a x hx]
  norm_num at hlog
  linarith

end SdpBounds.Hersch
