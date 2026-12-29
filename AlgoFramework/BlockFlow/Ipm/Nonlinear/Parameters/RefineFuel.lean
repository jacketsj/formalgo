import BlockFlow.Ipm.Nonlinear.Parameters.Refine
import BlockFlow.Ipm.Driver.DimensionSize

/-! # Public funding for refinement parameter searches

The data envelope bounds the trimmed error budget from below,
the edge count from above, and the conditioning denominator.
Together these bound every required dyadic exponent by a multiple
of the input scale logarithm.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Gen BlockFlow.Ipm.Driver

def refineFuel (degree ell : Nat) : Nat := (degree+170)*ell

-- Sketch: The step ratio is at most fifty, and its reciprocal
-- is at most B^170 by the trimmed Γ bound. The error reciprocal
-- fits B. The existing conditioning logarithm bound funds the
-- third search.
theorem refineFunded_of_bounds (d : RefineInput ℝ) {R : ℝ} {j : Nat}
    (hR : 2 ≤ R) (hm : 1 ≤ d.m) (hmB : d.m ≤ dyadicScale R)
    (hΓ : 1 / dyadicScale R ^ 169 ≤ d.gamma) (hΓhi : d.gamma ≤ 50*d.m)
    (he : 0 < d.epsilon) (he1 : d.epsilon ≤ 1) (heB : d.epsilon⁻¹ ≤ dyadicScale R)
    (hN : d.dimension ≤ dyadicScale R ^ (j+4)) :
    RefineFunded d (refineFuel j (scaleBits R)) := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < d.m := by linarith
  have hΓ0 : 0 < d.gamma := lt_of_lt_of_le (by positivity) hΓ
  have hpowers {k : Nat} (hk : k ≤ j+170) :
      B^k ≤ (2:ℝ)^refineFuel j (scaleBits R) := by
    rw [refineFuel,← dyadicScale_pow]
    exact pow_le_pow_right₀ (by linarith) hk
  have hstep : d.gamma/d.m ≤ 50 := (div_le_iff₀ hm0).mpr (by linarith)
  have hlo : (d.gamma/d.m)⁻¹ ≤ B^170 := by
    rw [inv_div]
    have hi : d.gamma⁻¹ ≤ B^169 := by
      have h := one_div_le_one_div_of_le (by positivity : 0 < 1/B^169) hΓ
      simpa [one_div] using h
    rw [div_eq_mul_inv,show (170:Nat)=1+169 by decide]
    exact mul_le_power hB0.le (by simpa using hmB) hi (by positivity)
  have hlog := refinementLog_le_scale hR hmB hN
  have hlog' : scaleBits (1+1300*d.m+d.dimension) ≤ refineFuel j (scaleBits R) :=
    (le_max_right _ _).trans (hlog.trans (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨max_le ?_ (hlo.trans (hpowers (by omega))),max_le ?_ ?_,(scaleBits_le_iff _ _).mp hlog'⟩
  · exact hstep.trans ((constant_le_power hB (by norm_num : (50:ℝ) ≤ 2^6)).trans (hpowers (by omega)))
  · exact heB.trans (by simpa using hpowers (k:=1) (by omega))
  · exact he1.trans ((show (1:ℝ) ≤ B by linarith).trans (by simpa using hpowers (k:=1) (by omega)))

end BlockFlow.Ipm.Nonlinear.Parameters
