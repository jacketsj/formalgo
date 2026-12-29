import BlockFlow.Ipm.Nonlinear.Size.Trial

/-!
# The nonlinear block solver's response precision

Paper §5.2. The chosen trial length and gap determine the allowed
response perturbation. Its inverse-polynomial magnitude supplies
a logarithmic accuracy parameter for the local block solver.
-/

namespace BlockFlow.Ipm.Nonlinear.Size

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) {j : ℕ} (e : ParameterEnvelope c j)

include e

-- Sketch: The rough K upper bound times 64 is at most B^(7j+106).
theorem allowance_lower {k : ℕ} (hk : k ≤ I.m) :
    1 / B (d := d)^(36*j+953) ≤ allowance (callPlan c k).gap (callPlan c k).K := by
  let x := B (d := d)
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hK := trial_power c e hk
  have hK1 : ((callPlan c k).K : ℝ)+1 ≤ x^(7*j+100) :=
    add_le_power_succ hx hK (one_le_pow₀ (by linarith))
  have hden : 64 * (((callPlan c k).K : ℝ)+1) ≤ x^(7*j+106) := by
    rw [show 7*j+106=6+(7*j+100) by omega]
    exact mul_le_power (by linarith) (constant_le_power hx (by norm_num)) hK1 (by positivity)
  unfold allowance
  rw [show 36*j+953=(29*j+847)+(7*j+106) by omega]
  exact div_ge_inv_power (by linarith) (by positivity) (gap_lower c e k) hden

-- Sketch: Bound each factor of Λ=4Y(1+(1+Y)s), including the
-- additional one in the response allowance denominator.
theorem perturbation_power :
    1 + SaddleSystem.lam (priceBound (initialBound c)) (2*overlap+1) ≤ B (d := d)^(3*j+73) := by
  let x := B (d := d)
  let Y := priceBound (initialBound c)
  let s : ℝ := 2*overlap+1
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hY0 : 0 ≤ Y := by unfold Y priceBound responseBound cutoff; positivity
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hY1 : 1 + Y ≤ x ^ (j+34) := add_le_power_succ hx (one_le_pow₀ hx1) (price_power c e)
  have hp : (1+Y)*s ≤ x ^ (2*j+36) := by
    rw [show 2*j+36=(j+34)+(j+2) by omega]
    exact mul_le_power hx0 hY1 e.rowMass hs0
  have hp1 : 1+(1+Y)*s ≤ x ^ (2*j+37) := add_le_power_succ hx (one_le_pow₀ hx1) hp
  have h4Y : 4*Y ≤ x^(j+35) := by
    rw [show j+35=2+(j+33) by omega]
    exact mul_le_power hx0 (constant_le_power hx (by norm_num)) (price_power c e) hY0
  have hlam : 4*Y*(1+(1+Y)*s) ≤ x^(3*j+72) := by
    rw [show 3*j+72=(j+35)+(2*j+37) by omega]
    exact mul_le_power hx0 h4Y hp1 (by positivity)
  change 1+4*Y*(1+(1+Y)*s) ≤ _
  exact add_le_power_succ hx (one_le_pow₀ hx1) hlam

-- Sketch: Divide the allowance by the positive perturbation factor.
theorem error_lower {k : ℕ} (hk : k ≤ I.m) :
    1 / B (d := d)^(39*j+1026) ≤ (callPlan c k).error := by
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hY : 0 ≤ priceBound (initialBound c) := by unfold priceBound responseBound cutoff; positivity
  have hs : 0 ≤ (2*overlap+1 : ℝ) := by positivity
  have hlam : 0 ≤ SaddleSystem.lam (priceBound (initialBound c)) (2*overlap+1) := by
    unfold SaddleSystem.lam
    positivity
  change _ ≤ allowance (callPlan c k).gap (callPlan c k).K /
    (1+SaddleSystem.lam (priceBound (initialBound c)) (2*overlap+1))
  rw [show 39*j+1026=(36*j+953)+(3*j+73) by omega]
  have hx : 0 < B (d := d) := by unfold B dyadicScale; positivity
  exact div_ge_inv_power hx (by linarith) (allowance_lower c e hk) (perturbation_power c e)

-- Sketch: The final block residual tolerance divides once more by
-- (1+M) and the width bound, both polynomial in B.
theorem rootError_lower {k : ℕ} (hk : k ≤ I.m) :
    1 / B (d := d)^(40*j+1059) ≤ rootError (initialBound c) k (callPlan c k) := by
  let x := B (d := d)
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hm := responseBound_nonneg hU
  have hM : 1 + responseBound (initialBound c) ≤ x^(j+32) :=
    add_le_power_succ hx (one_le_pow₀ (by linarith)) (response_power c e)
  have hk' : max 1 (k : ℝ) ≤ x^1 := by
    apply max_le
    · simpa using (show 1 ≤ x by linarith)
    · simpa using (show (k : ℝ) ≤ I.m by exact_mod_cast hk).trans
        (d.data.edges_le.trans (le_dyadicScale d.R))
  have hden : (1+responseBound (initialBound c))*max 1 (k : ℝ) ≤ x^(j+33) := by
    rw [show j+33=(j+32)+1 by omega]
    exact mul_le_power (by linarith) hM hk' (by positivity)
  unfold rootError
  rw [show 40*j+1059=(39*j+1026)+(j+33) by omega]
  exact div_ge_inv_power (by linarith) (by positivity) (error_lower c e hk) hden

-- Sketch: Take the reciprocal and convert the polynomial bound into an
-- explicit logarithmic bit count.
theorem rootError_bits {k : ℕ} (hk : k ≤ I.m) :
    scaleBits (1 / rootError (initialBound c) k (callPlan c k)) ≤ (40*j+1059)*scaleBits d.R :=
  scaleBits_le_mul_of_le_power (inv_le_power (by unfold dyadicScale; positivity) (rootError_lower c e hk))

end BlockFlow.Ipm.Nonlinear.Size
