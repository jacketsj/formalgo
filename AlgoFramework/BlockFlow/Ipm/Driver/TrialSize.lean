import BlockFlow.Ipm.Driver.ScalarAccuracySize
import BlockFlow.Algo.ScalarPlan

/-!
# L5: the leading trial iteration bound

Paper §5.2, "Stopping". A trial uses ceil(rate/μ) steps per
halving batch, with a logarithmic number of batches. The explicit
inverse-polynomial gap bound ensures that logarithmic count.
The primary estimate keeps rate, α and ℓ³ exactly, so the
leading factor remains near-linear in graph size. A separate
rough polynomial bound on K is used to choose local precision.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Algo

/-- A polynomial numerator and inverse-polynomial target give
a logarithmic halving count. -/
-- Sketch: Divide the size bounds, then apply the ceiling-log bound.
theorem halvingsFor_le_scale {R u z : ℝ} {a b : ℕ}
    (hR : 2 ≤ R) (hu : u ≤ dyadicScale R ^ a) (hz : 1 / dyadicScale R ^ b ≤ z) :
    halvingsFor u z ≤ (a + b) * scaleBits R := by
  have hB := hR.trans (le_dyadicScale R)
  have hB0 : 0 < dyadicScale R := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hdiv : u / z ≤ dyadicScale R ^ (a + b) := by
    rw [show u / z = u * (1 / z) by ring]
    exact mul_le_power hB0.le hu (inv_le_power hB0 hz) (by positivity)
  exact scaleBits_le_mul_of_le_power hdiv

/-- The batch length costs at most twice rate/μ, since rate≥1 and μ≤1. -/
-- Sketch: Round up with Nat.ceil_lt_add_one; absorb the added one.
theorem steps_le_batch {U s mu z : ℝ} (hU : 1 ≤ U) (hs : 0 ≤ s)
    (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) :
    (steps U s mu z : ℝ) ≤ 2 * (rate U s / mu) * (halvingsFor U (z / 32) : ℝ) := by
  have hr := rate_ge_one hU hs
  have hratio : 1 ≤ rate U s / mu := by
    rw [le_div_iff₀ hmu0, one_mul]
    linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ rate U s / mu by linarith)
  have hceil' : (⌈rate U s / mu⌉₊ : ℝ) ≤ 2 * (rate U s / mu) := by linarith
  unfold steps
  push_cast
  exact mul_le_mul_of_nonneg_right hceil' (Nat.cast_nonneg _)

variable {S : SaddleSystem} (a : ScalarData S)

/-- The halving count of the actual scalar plan is at most
(24k+1106)·ceil(log₂ R). -/
-- Sketch: ζ≥B^(-23k-1081), so ζ/32≥B^(-23k-1086).
-- With U≤B^(k+20), its ratio requires the given log count.
theorem scalarPlan_halving_count {R U m : ℝ} {s k : ℕ} {p : RefineParameters}
    (hR : 2 ≤ R) (hm : 0 ≤ m) (hmB : m ≤ dyadicScale R)
    (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hp : ParameterSizes p (dyadicScale R) k) (hh : a.h = p.h) :
    let z := scalarGapTolerance a U s p.eta
      (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h))
    halvingsFor U (z / 32) ≤ (24 * k + 1106) * scaleBits R := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hcoef := scalar_coefficient_sizes hB hmB hp
  have hα0 : 0 < p.alpha := by linarith [hp.alpha_lower]
  have hh0 : 0 < p.h := lt_of_lt_of_le (by positivity) hp.h_lower
  have hz := scalar_gap_lower a hB hU hUB hdim (Nat.cast_nonneg s) hs
    (hh.symm ▸ hp.h_lower) (hh.symm ▸ hp.h_upper) hcoef.1
    (by positivity : 0 ≤ (m + 1) / (p.alpha * p.h)) hcoef.2 hp.eta_lower
  have hz32 : 1 / B ^ (23 * k + 1086) ≤
      scalarGapTolerance a U s p.eta (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h)) / 32 := by
    rw [show 23 * k + 1086 = (23 * k + 1081) + 5 by omega]
    exact div_ge_inv_power hB0 (by norm_num) hz (constant_le_power hB (by norm_num))
  rw [show 24 * k + 1106 = (k + 20) + (23 * k + 1086) by omega]
  exact halvingsFor_le_scale hR hUB hz32

/-- The leading iteration bound retains the exact rate and αℓ³
dependence, with only the halving factor replaced by a logarithm. -/
-- Sketch: Apply steps_le_batch and scalarPlan_halving_count, then use
-- μ=κ/(αℓ³), κ=1/10000.
theorem scalarPlan_K_le {R U m : ℝ} {s k : ℕ} {p : RefineParameters}
    (hR : 2 ≤ R) (hm : 0 ≤ m) (hmB : m ≤ dyadicScale R)
    (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hp : ParameterSizes p (dyadicScale R) k) (hh : a.h = p.h) (hmu : S.mu = p.mu) :
    let plan := scalarPlan a U s p.eta (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h))
    (plan.K : ℝ) ≤ 20000 * rate U s * p.alpha * p.ell ^ 3 *
      ((24 * k + 1106) * scaleBits R : ℕ) := by
  let z := scalarGapTolerance a U s p.eta (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h))
  have hcount := scalarPlan_halving_count a hR hm hmB hU hUB hdim hs hp hh
  have hcountR : (halvingsFor U (z / 32) : ℝ) ≤ ((24 * k + 1106) * scaleBits R : ℕ) := by
    exact_mod_cast hcount
  have hbatch := steps_le_batch hU (Nat.cast_nonneg s) S.mu_pos S.mu_le_one (z := z)
  have hrate0 : 0 ≤ rate U s := zero_le_one.trans (rate_ge_one hU (by positivity))
  have hα0 : 0 < p.alpha := by linarith [hp.alpha_lower]
  have he0 : 0 < p.ell := by linarith [hp.ell_lower]
  change (steps U s S.mu z : ℝ) ≤ _
  calc
    _ ≤ 2 * (rate U s / S.mu) * (halvingsFor U (z / 32) : ℝ) := hbatch
    _ ≤ 2 * (rate U s / S.mu) * ((24 * k + 1106) * scaleBits R : ℕ) :=
      mul_le_mul_of_nonneg_left hcountR (by positivity [S.mu_pos])
    _ = _ := by
      rw [hmu]
      unfold RefineParameters.mu Ipm.Saddle.kappa
      field_simp
      ring

/-- A rough polynomial bound on K for the local-precision caps.
The sharper leading factor is scalarPlan_K_le. -/
-- Sketch: ceil(rate/μ)≤2rate/μ≤B^(6k+85) and the logarithmic
-- halving count is ≤B^(k+12). Multiply the two bounds.
theorem scalarPlan_K_power {R U m : ℝ} {s k : ℕ} {p : RefineParameters}
    (hR : 2 ≤ R) (hm : 0 ≤ m) (hmB : m ≤ dyadicScale R)
    (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hp : ParameterSizes p (dyadicScale R) k) (hh : a.h = p.h) (hmu : S.mu = p.mu) :
    let plan := scalarPlan a U s p.eta (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h))
    (plan.K : ℝ) ≤ dyadicScale R ^ (7 * k + 97) := by
  let B := dyadicScale R
  let z := scalarGapTolerance a U s p.eta (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h))
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hcount := scalarPlan_halving_count a hR hm hmB hU hUB hdim hs hp hh
  have hcountR : (halvingsFor U (z / 32) : ℝ) ≤ ((24 * k + 1106) * scaleBits R : ℕ) := by
    exact_mod_cast hcount
  have hk1 : (k : ℝ) + 1 ≤ B ^ k := by
    have hnat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
    have hcast : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
    exact hcast.trans (pow_le_pow_left₀ (by norm_num) hB _)
  have hc : 24 * (k : ℝ) + 1106 ≤ B ^ (k + 11) := calc
    _ ≤ ((k : ℝ) + 1) * 2048 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ B ^ k * B ^ 11 := mul_le_mul hk1 (constant_le_power hB (by norm_num))
      (by norm_num) (by positivity)
    _ = _ := by rw [pow_add]
  have hbits : (scaleBits R : ℝ) ≤ B := by
    unfold B dyadicScale
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := scaleBits R))
  have hcountB : (halvingsFor U (z / 32) : ℝ) ≤ B ^ (k + 12) := calc
    _ ≤ (24 * (k : ℝ) + 1106) * scaleBits R := by exact_mod_cast hcount
    _ ≤ B ^ (k + 11) * B := mul_le_mul hc hbits (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ]
  have hrateB := rate_power hB (show 0 ≤ U by linarith) hUB hs
  have hmuB : 1 / S.mu ≤ B ^ (4 * k + 44) := by rw [hmu]; exact inv_le_power hB0 hp.mu_lower
  have hratioB : rate U s / S.mu ≤ B ^ (6 * k + 84) := by
    rw [show rate U s / S.mu = rate U s * (1 / S.mu) by ring,
      show 6 * k + 84 = (2 * k + 40) + (4 * k + 44) by omega]
    exact mul_le_power hB0.le hrateB hmuB (by positivity [S.mu_pos])
  have hhbatch : 2 * (rate U s / S.mu) ≤ B ^ (6 * k + 85) := calc
    _ ≤ B ^ (6 * k + 84) * B := by
      rw [mul_comm 2]
      exact mul_le_mul hratioB hB (by norm_num) (by positivity)
    _ = _ := by rw [← pow_succ]
  change (steps U s S.mu z : ℝ) ≤ _
  calc
    _ ≤ 2 * (rate U s / S.mu) * (halvingsFor U (z / 32) : ℝ) :=
      steps_le_batch hU (Nat.cast_nonneg s) S.mu_pos S.mu_le_one
    _ ≤ B ^ (7 * k + 97) := by
      rw [show 7 * k + 97 = (6 * k + 85) + (k + 12) by omega]
      exact mul_le_power hB0.le hhbatch hcountB (Nat.cast_nonneg _)

end BlockFlow.Ipm.Driver
