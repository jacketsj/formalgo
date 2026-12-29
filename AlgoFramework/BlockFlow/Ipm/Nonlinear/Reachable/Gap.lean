import BlockFlow.Ipm.Nonlinear.Reachable.Progress

/-! # Accuracy threshold on guarded raw jobs

The trial gap and halving count depend solely on numerical formulas.
The modulus is the existing generic regularity estimate. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

open Driver Loop Gen Saddle Rbcd Rbcd.Budget Raw Parameters Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat}
  (c : NumericJob d a) {j : Nat} (e : Envelope c j)

include e

-- Sketch: The base cost uses m≤B, ε⁻¹≤B, and the constant 200≤B⁸.
omit e in
theorem baseCost_power : baseCost c ≤ dyadicScale d.R ^ 10 := by
  let x := dyadicScale d.R
  have h := d.data.mono (le_dyadicScale d.R)
  have hx : 2 ≤ x := h.two_le
  have hx0 : 0 ≤ x := by linarith
  have hε : 0 < d.ε := d.eps_pos
  have hm : (I.m : ℝ) ≤ x ^ 1 := by simpa using h.edges_le
  have he : 1 / d.ε ≤ x ^ 1 := by simpa [one_div] using h.inv_eps_le
  change 200 * (I.m : ℝ) / d.ε ≤ x ^ 10
  rw [show 200 * (I.m : ℝ) / d.ε = (200 * I.m) * (1 / d.ε) by ring]
  exact mul_le_power (a := 9) (b := 1) hx0
    (mul_le_power (a := 8) (b := 1) hx0 (constant_le_power hx (by norm_num)) hm (by positivity))
    he (by positivity)

-- Sketch: The bound on the scalar progress argument suffices for
-- the generic radius and modulus estimate.
theorem regularity :
    1 / dyadicScale d.R ^ (3 * j + 68) ≤ radius c ∧
      lip c ≤ dyadicScale d.R ^ (9 * j + 203) := by
  have hα := (hyp c).α_pos
  have he := d.eps_pos
  have h := Size.regularity_power I (d.data.two_le.trans (le_dyadicScale d.R))
    (d.data.edges_le.trans (le_dyadicScale d.R)) d.curvature.1 (Size.curvature_power (d := d))
    (hyp c).h_pos e.parameters.h_upper e.parameters.alpha_lower
    (show 0 ≤ progressBound c by unfold progressBound; positivity) (progress_power c e)
    (show 0 ≤ baseCost c by unfold baseCost; positivity) (baseCost_power c)
  exact ⟨by simpa only [radius,show (3*j+56)+12=3*j+68 by omega] using h.1,
    by simpa only [lip,show 3*(3*j+56)+35=9*j+203 by omega] using h.2⟩

omit e in
theorem lip_nonneg : 0 ≤ lip c := by
  have hα := (hyp c).α_pos
  have hL := zero_lt_one.trans_le d.curvature.1
  have he := d.eps_pos
  unfold lip Local.lip Local.modulus Local.growth progressBound baseCost
  positivity

-- Sketch: The Lipschitz bound plus row mass controls the denominator
-- of the distance threshold. Square the distance and divide by the
-- common magnitude bound in the gap formula.
theorem gap_lower (k : ℕ) :
    1 / dyadicScale d.R ^ (29 * j + 847) ≤ (trialPlan c k).gap := by
  let x := dyadicScale d.R
  let Y := priceBound (initialBound c)
  let s : ℝ := 2 * cutOverlap d.R + 1
  let δ := distance (radius c) (params c).eta (lip c) s
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hY0 : 0 ≤ Y := by unfold Y priceBound responseBound cutoff; positivity
  have hY : Y ≤ x ^ (j + 33) := price_power c e
  have hF0 := lip_nonneg c
  have hr := regularity c e
  have htwo : (2 : ℝ) ≤ x ^ (9 * j + 203) := hx.trans
    (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 9 * j + 203 by omega))
  have hs := e.rowMass.trans (pow_le_pow_right₀ hx1 (show j + 2 ≤ 9 * j + 203 by omega))
  have hden : 2 + lip c + s ≤ x ^ (9 * j + 205) := calc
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
    Gen.halvingsFor (initialBound c) ((trialPlan c k).gap / 32) ≤ (30*j+872)*scaleBits d.R := by
  have hx : 2 ≤ dyadicScale d.R := d.data.two_le.trans (le_dyadicScale d.R)
  have hg : 1 / dyadicScale d.R^(29*j+852) ≤ (trialPlan c k).gap / 32 := by
    rw [show 29*j+852=(29*j+847)+5 by omega]
    exact div_ge_inv_power (by linarith) (by norm_num) (gap_lower c e k)
      (constant_le_power hx (by norm_num))
  have h := halvingsFor_le_scale d.data.two_le e.U_upper hg
  simpa only [show (j+20)+(29*j+852)=30*j+872 by omega] using h

end BlockFlow.Ipm.Nonlinear.Reachable.NumericJob
