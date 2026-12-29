import BlockFlow.Ipm.Nonlinear.Reachable.Gap

/-! # Trial count and sampling perturbation allowance

The batch ratio and logarithmic halving count bound the total
number of steps independently of the quality of the cut family. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

open Driver Loop Gen Saddle Rbcd Rbcd.Budget Raw Parameters Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat}
  (c : NumericJob d a) {j : Nat} (e : Envelope c j)

include e

-- Sketch: The rough polynomial K bound is used only to choose
-- sampling and block-response precision. The leading iteration
-- estimate above retains a linear size factor.
theorem trial_power {k : ℕ} (hk : k ≤ I.m) :
    ((trialPlan c k).K : ℝ) ≤ dyadicScale d.R ^ (7*j+99) := by
  let x := dyadicScale d.R
  let R := rate (initialBound c) ((2 * cutOverlap d.R + 1 : ℝ) * k)
  let z := (trialPlan c k).gap
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hk1 : (j : ℝ) + 1 ≤ x^j := by
    have hn : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j))
    have hn' : (j : ℝ) + 1 ≤ (2 : ℝ)^j := by exact_mod_cast hn
    exact hn'.trans (pow_le_pow_left₀ (by norm_num) hx _)
  have hc : 30 * (j : ℝ) + 872 ≤ x ^ (j+10) := calc
    _ ≤ ((j : ℝ) + 1)*1024 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    _ ≤ x^j*x^10 :=
      mul_le_mul hk1 (constant_le_power hx (by norm_num)) (by norm_num) (by positivity)
    _ = _ := by rw [pow_add]
  have hcountR : (Gen.halvingsFor (initialBound c) (z/32) : ℝ) ≤
      (30*(j : ℝ)+872)*scaleBits d.R := by exact_mod_cast halving_count c e k
  have hcountB : (Gen.halvingsFor (initialBound c) (z/32) : ℝ) ≤ x^(j+11) := calc
    _ ≤ _ := hcountR
    _ ≤ x^(j+10)*x := mul_le_mul hc (bits_le_dyadic d.R) (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ]
  have hR := block_rate_power c e hk
  have hmu : 1 / (saddle c).mu ≤ x ^ (4*j+44) :=
    inv_le_power hx0 e.parameters.mu_lower
  have hratio : R / (saddle c).mu ≤ x^(6*j+86) := by
    rw [show R / (saddle c).mu = R * (1 / (saddle c).mu) by ring,
      show 6*j+86=(2*j+42)+(4*j+44) by omega]
    exact mul_le_power hx0.le hR hmu (by positivity [(saddle c).mu_pos])
  have htwo : 2 * (R / (saddle c).mu) ≤ x^(6*j+87) := by
    rw [show 6*j+87=1+(6*j+86) by omega]
    exact mul_le_power hx0.le (by simpa using hx) hratio (by
      have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
      unfold R rate
      positivity [(saddle c).mu_pos])
  change (steps (initialBound c) ((2*cutOverlap d.R+1 : ℝ)*k) (saddle c).mu z : ℝ) ≤ _
  calc
    _ ≤ 2 * (R / (saddle c).mu) * Gen.halvingsFor (initialBound c) (z/32) :=
      steps_le_batch (initialBound_one c) (by positivity) (saddle c).mu_pos (saddle c).mu_le_one
    _ ≤ x ^ (7*j+98) := by
      rw [show 7*j+98=(6*j+87)+(j+11) by omega]
      exact mul_le_power hx0.le htwo hcountB (by positivity)
    _ ≤ x ^ (7*j+99) := pow_le_pow_right₀ (by linarith) (by omega)

-- Sketch: The rough K upper bound times 64 is at most B^(7j+106).
theorem allowance_lower {k : ℕ} (hk : k ≤ I.m) :
    1 / dyadicScale d.R^(36*j+953) ≤ allowance (trialPlan c k).gap (trialPlan c k).K := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hK := trial_power c e hk
  have hK1 : ((trialPlan c k).K : ℝ)+1 ≤ x^(7*j+100) :=
    add_le_power_succ hx hK (one_le_pow₀ (by linarith))
  have hden : 64 * (((trialPlan c k).K : ℝ)+1) ≤ x^(7*j+106) := by
    rw [show 7*j+106=6+(7*j+100) by omega]
    exact mul_le_power (by linarith) (constant_le_power hx (by norm_num)) hK1 (by positivity)
  unfold allowance
  rw [show 36*j+953=(29*j+847)+(7*j+106) by omega]
  exact div_ge_inv_power (by linarith) (by positivity) (gap_lower c e k) hden

end BlockFlow.Ipm.Nonlinear.Reachable.NumericJob
