import SdpBounds.Proofs.HerschAlgebra
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Hersch variational potential

This file formalizes equation (12).  The Fréchet derivative of the explicit
logarithmic potential is represented by the Hersch-transformed sphere point,
with the exact factor `2 / (1 - ‖a‖²)`.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def pointPotential (a x : E) : ℝ :=
  Real.log (denom a x) - Real.log (1 - normSq a)

@[simp] theorem pointPotential_zero (x : E) :
    pointPotential (0 : E) x = 0 := by
  simp [pointPotential, Multigraph.normSq]

theorem hasFDerivAt_denom (a x : E) (hx : normSq x = 1) :
    HasFDerivAt (fun b => denom b x)
      (2 • innerSL ℝ (a + x)) a := by
  have h := ((hasFDerivAt_id a).add_const x).norm_sq
  have heq : (fun b => denom b x) = (fun b => ‖id b + x‖ ^ 2) := by
    funext b
    simp only [denom, normSq, norm_add_sq_real, real_inner_comm]
    change ‖x‖ ^ 2 = 1 at hx
    simp only [id_eq]
    nlinarith
  rw [heq]
  exact h.congr_fderiv (by simp)

theorem hasFDerivAt_one_sub_normSq (a : E) :
    HasFDerivAt (fun b => 1 - normSq b)
      (-(2 • innerSL ℝ a)) a := by
  have h := ((hasFDerivAt_const (𝕜 := ℝ) (x := a) (1 : ℝ)).sub (hasFDerivAt_id a).norm_sq)
  exact h.congr_fderiv (by simp)

theorem hasFDerivAt_pointPotential {a x : E}
    (ha : normSq a < 1) (hx : normSq x = 1) :
    HasFDerivAt (fun b => pointPotential b x)
      ((2 / (1 - normSq a)) • innerSL ℝ (transform a x)) a := by
  have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hx)
  have hr : 1 - normSq a ≠ 0 := ne_of_gt (sub_pos.mpr ha)
  have h :=
    ((hasFDerivAt_denom a x hx).log hd).sub
      ((hasFDerivAt_one_sub_normSq a).log hr)
  refine h.congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    transform, numer, smul_eq_mul, inner_smul_left,
    starRingEnd_apply, star_id_of_comm, inner_add_left,
    ContinuousLinearMap.neg_apply]
  field_simp [hd, hr]
  simp only [denom, normSq, inner_smul_left, starRingEnd_apply,
    star_id_of_comm, inner_add_left]
  ring

end SdpBounds.Hersch
