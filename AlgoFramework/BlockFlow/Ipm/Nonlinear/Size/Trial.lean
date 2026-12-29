import BlockFlow.Ipm.Nonlinear.Size.Regularity
import BlockFlow.Ipm.Driver.TrialSize

/-!
# Logarithmic contraction count of the nonlinear block trial

Paper §5.2. The residual-test distance threshold and Lyapunov gap
are inverse polynomial. The number of halving batches is therefore
logarithmic even for nonlinear block responses.
-/

namespace BlockFlow.Ipm.Nonlinear.Size

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen
open BlockFlow.Rbcd.Budget

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) {j : ℕ} (e : ParameterEnvelope c j)

include e

-- Sketch: The Lipschitz bound plus row mass controls the denominator
-- of the distance threshold. Square the distance and divide by the
-- common magnitude bound in the gap formula.
theorem gap_lower (k : ℕ) :
    1 / B (d := d) ^ (29 * j + 847) ≤ (callPlan c k).gap := by
  let x := B (d := d)
  let Y := priceBound (initialBound c)
  let s : ℝ := 2 * overlap + 1
  let δ := distance (callRadius c) c.params.eta (callLip c) s
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hY0 : 0 ≤ Y := by unfold Y priceBound responseBound cutoff; positivity
  have hY : Y ≤ x ^ (j + 33) := price_power c e
  have hF0 := callLip_nonneg c
  have hr := call_regularity c e
  have htwo : (2 : ℝ) ≤ x ^ (9 * j + 203) := hx.trans
    (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 9 * j + 203 by omega))
  have hs := e.rowMass.trans (pow_le_pow_right₀ hx1 (show j + 2 ≤ 9 * j + 203 by omega))
  have hden : 2 + callLip c + s ≤ x ^ (9 * j + 205) := calc
    _ ≤ x ^ (9 * j + 203) * 3 := by linarith only [htwo, hr.2, hs]
    _ ≤ x ^ (9 * j + 203) * x ^ 2 :=
      mul_le_mul_of_nonneg_left (constant_le_power hx (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]
  have hd : 1 / x ^ (14 * j + 406) ≤ δ := by
    unfold δ distance
    refine le_min ((inv_power_le_of_le hx (show 3*j+68 ≤ 14*j+406 by omega)).trans hr.1) ?_
    rw [show 14*j+406 = (5*j+201)+(9*j+205) by omega]
    exact div_ge_inv_power hx0 (by unfold s; positivity) e.parameters.eta_lower hden
  have hdsq : 1 / x ^ (28 * j + 812) ≤ δ^2 := calc
    _ = (1 / x ^ (14*j+406))^2 := by
      rw [div_pow, one_pow, ← pow_mul, show (14*j+406)*2=28*j+812 by omega]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hd _
  have hYden : 2 * (1 + Y) ≤ x ^ (j + 35) := by
    have h1 : 1 ≤ x ^ (j + 33) := one_le_pow₀ hx1
    calc
      _ ≤ x ^ (j + 33) * 4 := by linarith
      _ ≤ x ^ (j + 33) * x ^ 2 :=
        mul_le_mul_of_nonneg_left (constant_le_power hx (by norm_num)) (by positivity)
      _ = _ := by rw [← pow_add]
  change 1 / x ^ (29*j+847) ≤ min 1 (δ^2 / (2 * (1 + Y)))
  refine le_min ((div_le_one (pow_pos hx0 _)).mpr (one_le_pow₀ hx1)) ?_
  rw [show 29*j+847=(28*j+812)+(j+35) by omega]
  exact div_ge_inv_power hx0 (by positivity) hdsq hYden

-- Sketch: Gap/32 loses only five powers of the input scale.
theorem halving_count (k : ℕ) :
    Gen.halvingsFor (initialBound c) ((callPlan c k).gap / 32) ≤ (30*j+872)*scaleBits d.R := by
  have hx : 2 ≤ B (d := d) := d.data.two_le.trans (le_dyadicScale d.R)
  have hg : 1 / B (d := d)^(29*j+852) ≤ (callPlan c k).gap / 32 := by
    rw [show 29*j+852=(29*j+847)+5 by omega]
    exact div_ge_inv_power (by linarith) (by norm_num) (gap_lower c e k)
      (constant_le_power hx (by norm_num))
  have h := halvingsFor_le_scale d.data.two_le e.U_upper hg
  simpa only [show (j+20)+(29*j+852)=30*j+872 by omega] using h

-- Sketch: Each batch costs at most twice rate/µ. Substitute the
-- definition of regularization and keep the logarithmic count explicit.
theorem trial_leading (k : ℕ) :
    ((callPlan c k).K : ℝ) ≤ 20000 * rate (initialBound c) ((2*overlap+1 : ℝ)*k) *
      c.params.alpha * c.params.ell^3 * ((30*j+872)*scaleBits d.R : ℕ) := by
  let R := rate (initialBound c) ((2 * overlap + 1 : ℝ) * k)
  let z := (callPlan c k).gap
  have hs0 : 0 ≤ (2 * overlap + 1 : ℝ) * k := by positivity
  have hR0 : 0 ≤ R := le_trans zero_le_one (rate_ge_one (initialBound_one c) hs0)
  have hα := c.hyp.α_pos
  have hell : 0 < c.params.ell := by linarith [e.parameters.ell_lower]
  have hmu0 := c.saddle.mu_pos
  have hbatch := steps_le_batch (initialBound_one c) hs0 hmu0 c.saddle.mu_le_one (z := z)
  have hcount : (Gen.halvingsFor (initialBound c) (z/32) : ℝ) ≤ ((30*j+872)*scaleBits d.R : ℕ) :=
    by exact_mod_cast halving_count c e k
  have hmu : c.saddle.mu = c.params.mu := rfl
  have heq : 2 * (R / c.saddle.mu) = 20000 * R * c.params.alpha * c.params.ell^3 := by
    rw [hmu]
    unfold RefineParameters.mu Saddle.kappa
    field_simp
    ring
  change (steps (initialBound c) ((2*overlap+1 : ℝ)*k) c.saddle.mu z : ℝ) ≤ _
  calc
    _ ≤ 2 * (R / c.saddle.mu) * Gen.halvingsFor (initialBound c) (z/32) := hbatch
    _ ≤ 2 * (R / c.saddle.mu) * ((30*j+872)*scaleBits d.R : ℕ) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by rw [heq]

-- Sketch: The rough polynomial K bound is used only to choose
-- sampling and block-response precision. The leading iteration
-- estimate above retains a linear size factor.
theorem trial_power {k : ℕ} (hk : k ≤ I.m) :
    ((callPlan c k).K : ℝ) ≤ B (d := d) ^ (7*j+99) := by
  let x := B (d := d)
  let R := rate (initialBound c) ((2 * overlap + 1 : ℝ) * k)
  let z := (callPlan c k).gap
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hk1 : (j : ℝ) + 1 ≤ x^j := by
    have hn : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j))
    have hn' : (j : ℝ) + 1 ≤ (2 : ℝ)^j := by exact_mod_cast hn
    exact hn'.trans (pow_le_pow_left₀ (by norm_num) hx _)
  have hc : 30 * (j : ℝ) + 872 ≤ x ^ (j+10) := calc
    _ ≤ ((j : ℝ) + 1)*1024 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    _ ≤ x^j*x^10 := mul_le_mul hk1 (constant_le_power hx (by norm_num)) (by norm_num) (by positivity)
    _ = _ := by rw [pow_add]
  have hcountR : (Gen.halvingsFor (initialBound c) (z/32) : ℝ) ≤
      (30*(j : ℝ)+872)*scaleBits d.R := by exact_mod_cast halving_count c e k
  have hcountB : (Gen.halvingsFor (initialBound c) (z/32) : ℝ) ≤ x^(j+11) := calc
    _ ≤ _ := hcountR
    _ ≤ x^(j+10)*x := mul_le_mul hc (bits_le_dyadic d.R) (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ]
  have hR := block_rate_power c e hk
  have hmu : 1 / c.saddle.mu ≤ x ^ (4*j+44) :=
    inv_le_power hx0 e.parameters.mu_lower
  have hratio : R / c.saddle.mu ≤ x^(6*j+86) := by
    rw [show R / c.saddle.mu = R * (1 / c.saddle.mu) by ring,
      show 6*j+86=(2*j+42)+(4*j+44) by omega]
    exact mul_le_power hx0.le hR hmu (by positivity [c.saddle.mu_pos])
  have htwo : 2 * (R / c.saddle.mu) ≤ x^(6*j+87) := by
    rw [show 6*j+87=1+(6*j+86) by omega]
    exact mul_le_power hx0.le (by simpa using hx) hratio (by
      have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
      unfold R rate
      positivity [c.saddle.mu_pos])
  change (steps (initialBound c) ((2*overlap+1 : ℝ)*k) c.saddle.mu z : ℝ) ≤ _
  calc
    _ ≤ 2 * (R / c.saddle.mu) * Gen.halvingsFor (initialBound c) (z/32) :=
      steps_le_batch (initialBound_one c) (by positivity) c.saddle.mu_pos c.saddle.mu_le_one
    _ ≤ x ^ (7*j+98) := by
      rw [show 7*j+98=(6*j+87)+(j+11) by omega]
      exact mul_le_power hx0.le htwo hcountB (by positivity)
    _ ≤ x ^ (7*j+99) := pow_le_pow_right₀ (by linarith) (by omega)

end BlockFlow.Ipm.Nonlinear.Size
