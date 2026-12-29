import BlockFlow.Ipm.Driver.NoiseSize

/-!
# L5: logarithmic local-search caps of the scalar solver

Paper §5.2, "Size of local solutions". Bound the three actual
ScalarData caps using the previously proved data and local-error
sizes. The downward search denominator is inverse polynomial;
the upward endpoint and the inverse of the bracket's derivative
margin are polynomial. Thus all three caps are O(log R).
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget

/-- Upward local search takes at most (k+35)·ceil(log₂ R) steps. -/
-- Sketch: 1+cutoff U≤B^(k+30); absorb the five extra steps in the
-- positive bit count.
theorem scalar_upCap_log {R U : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20)) :
    ScalarData.upCap (cutoff U) ≤ (k + 35) * scaleBits R := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hcut := cutoff_power hB (show 0 ≤ U by linarith) hUB
  have harg : 1 + cutoff U ≤ B ^ (k + 30) :=
    add_le_power_succ hB (one_le_pow₀ (by linarith)) hcut
  have h := scaleBits_le_mul_of_le_power (R := R) harg
  unfold ScalarData.upCap halvingsFor
  rw [div_one]
  change scaleBits (1 + cutoff U) + 5 ≤ _
  calc
    _ ≤ (k + 30) * scaleBits R + 5 := Nat.add_le_add_right h _
    _ ≤ (k + 30) * scaleBits R + 5 * scaleBits R :=
      Nat.add_le_add_left (by have hp := scaleBits_pos hR; omega) _
    _ = _ := by ring

/-- A rough polynomial bound on the up cap, used to size the downward search. -/
-- Sketch: k+35≤64(k+1)≤B^(k+6), and scaleBits R≤B.
theorem scalar_upCap_power {R U : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20)) :
    (ScalarData.upCap (cutoff U) : ℝ) ≤ dyadicScale R ^ (k + 7) := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hk1 : (k : ℝ) + 1 ≤ B ^ k := by
    have hnat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
    have hcast : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
    exact hcast.trans (pow_le_pow_left₀ (by norm_num) hB _)
  have hc : (k : ℝ) + 35 ≤ B ^ (k + 6) := calc
    _ ≤ ((k : ℝ) + 1) * 64 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ B ^ k * B ^ 6 := mul_le_mul hk1 (constant_le_power hB (by norm_num))
      (by norm_num) (by positivity)
    _ = _ := by rw [pow_add]
  have hbits : (scaleBits R : ℝ) ≤ B := by
    unfold B dyadicScale
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := scaleBits R))
  calc
    _ ≤ ((k : ℝ) + 35) * scaleBits R := by exact_mod_cast scalar_upCap_log hR hU hUB
    _ ≤ B ^ (k + 6) * B := mul_le_mul hc hbits (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ]

/-- Downward local search takes at most (4k+99)·ceil(log₂ R) steps. -/
-- Sketch: Its numerator U+Bmax+rate·upCap≤B^(3k+89); divide
-- by Bmin≥B^(-k-10) and use the ceiling-log bound.
theorem scalar_downCap_log {R U s Bmin Bmax : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hsB : s ≤ dyadicScale R ^ (k + 2))
    (hmin : 1 / dyadicScale R ^ (k + 10) ≤ Bmin)
    (hmaxB : Bmax ≤ dyadicScale R ^ 87) :
    ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax ≤ (4 * k + 99) * scaleBits R := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hrate := rate_power hB (show 0 ≤ U by linarith) hUB hsB
  have hup := scalar_upCap_power hR hU hUB
  have hprod : rate U s * (ScalarData.upCap (cutoff U) : ℝ) ≤ B ^ (3 * k + 47) := by
    rw [show 3 * k + 47 = (2 * k + 40) + (k + 7) by omega]
    exact mul_le_power hB0 hrate hup (by positivity)
  have hU' := hUB.trans (pow_le_pow_right₀ hB1 (show k + 20 ≤ 3 * k + 87 by omega))
  have hm' := hmaxB.trans (pow_le_pow_right₀ hB1 (show 87 ≤ 3 * k + 87 by omega))
  have hp' := hprod.trans (pow_le_pow_right₀ hB1 (show 3 * k + 47 ≤ 3 * k + 87 by omega))
  have hnum : U + Bmax + rate U s * ScalarData.upCap (cutoff U) ≤ B ^ (3 * k + 89) := calc
    _ ≤ B ^ (3 * k + 87) * 3 := by linarith only [hU', hm', hp']
    _ ≤ B ^ (3 * k + 87) * B ^ 2 := mul_le_mul_of_nonneg_left
      (constant_le_power hB (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]
  unfold ScalarData.downCap
  rw [show 4 * k + 99 = (3 * k + 89) + (k + 10) by omega]
  exact halvingsFor_le_scale hR hnum hmin

variable {S : SaddleSystem} (a : ScalarData S)

/-- The scalar root tolerance is at least B^(-34k-1454). -/
-- Sketch: Its numerator is min(ε,1)≥B^(-33k-1366);
-- its denominator is 1+responseBound≤B^(k+88).
theorem scalar_rootError_lower {R U epsilon : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hh : 1 / dyadicScale R ^ 85 ≤ a.h)
    (he : 1 / dyadicScale R ^ (33 * k + 1366) ≤ epsilon) :
    1 / dyadicScale R ^ (34 * k + 1454) ≤ a.rootError (cutoff U) epsilon := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hY := scalar_priceBound_power a hB hU hUB hdim hh
  have hr := (a.responseBound_le_priceBound (cutoff U)).trans hY
  have hden : 1 + a.responseBound (cutoff U) ≤ B ^ (k + 88) :=
    add_le_power_succ hB (one_le_pow₀ (by linarith)) hr
  have hnum : 1 / B ^ (33 * k + 1366) ≤ min epsilon 1 :=
    le_min he ((div_le_one (pow_pos hB0 _)).mpr (one_le_pow₀ (by linarith)))
  unfold ScalarData.rootError
  rw [show 34 * k + 1454 = (33 * k + 1366) + (k + 88) by omega]
  exact div_ge_inv_power hB0 (by linarith [a.responseBound_nonneg (cutoff U)]) hnum hden

/-- Bisection takes at most (43k+1830)·ceil(log₂ R) steps. -/
-- Sketch: The bound on downCap gives 4^downCap≤B^(8k+198).
-- The full bisection numerator is ≤B^(9k+376), and the scalar root
-- tolerance is ≥B^(-34k-1454).
theorem scalar_bisCap_log {R U s Bmin Bmax epsilon : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hsB : s ≤ dyadicScale R ^ (k + 2))
    (hhlo : 1 / dyadicScale R ^ 85 ≤ a.h) (hhhi : a.h ≤ 15)
    (hmin : 1 / dyadicScale R ^ (k + 10) ≤ Bmin)
    (hmax : 0 ≤ Bmax) (hmaxB : Bmax ≤ dyadicScale R ^ 87)
    (he : 1 / dyadicScale R ^ (33 * k + 1366) ≤ epsilon) :
    a.bisCap (cutoff U) U (rate U s) Bmin Bmax epsilon ≤ (43 * k + 1830) * scaleBits R := by
  let B := dyadicScale R
  let down := ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hdown : down ≤ (4 * k + 99) * scaleBits R :=
    scalar_downCap_log hR hU hUB hsB hmin hmaxB
  have hfour : (4 : ℝ) ^ down ≤ B ^ (8 * k + 198) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
    change ((2 : ℝ) ^ 2) ^ down ≤ dyadicScale R ^ (8 * k + 198)
    rw [← pow_mul, dyadicScale_pow]
    apply pow_le_pow_right₀ (by norm_num)
    rw [show 8 * k + 198 = 2 * (4 * k + 99) by omega, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hdown
  have hh4 : a.h ≤ B ^ 4 := hhhi.trans (constant_le_power hB (by norm_num))
  have hBh : Bmax * a.h ≤ B ^ 91 :=
    mul_le_power (a := 87) (b := 4) hB0.le hmaxB hh4 a.h_pos.le
  have hterm : Bmax * a.h * (4 : ℝ) ^ down ≤ B ^ (8 * k + 289) := by
    rw [show 8 * k + 289 = 91 + (8 * k + 198) by omega]
    exact mul_le_power hB0.le hBh hfour (by positivity)
  have hterm200 : Bmax * a.h * (4 : ℝ) ^ down / 200 ≤ B ^ (8 * k + 289) :=
    (div_le_self (by positivity [a.h_pos]) (by norm_num)).trans hterm
  have hfactor : 1 + Bmax * a.h * (4 : ℝ) ^ down / 200 ≤ B ^ (8 * k + 290) :=
    add_le_power_succ hB (one_le_pow₀ hB1) hterm200
  have hup := scalar_up_endpoint_power hB hU hUB
  have hi := inv_le_power hB0 hhlo
  have hwidth : (2 : ℝ) ^ ScalarData.upCap (cutoff U) + 1 / a.h ≤ B ^ (k + 86) :=
    add_le_power_succ hB (hup.trans (pow_le_pow_right₀ hB1 (by omega)))
      (hi.trans (pow_le_pow_right₀ hB1 (by omega)))
  have hnum : (1 + Bmax * a.h * (4 : ℝ) ^ down / 200) *
      ((2 : ℝ) ^ ScalarData.upCap (cutoff U) + 1 / a.h) ≤ B ^ (9 * k + 376) := by
    rw [show 9 * k + 376 = (8 * k + 290) + (k + 86) by omega]
    exact mul_le_power hB0.le hfactor hwidth (by positivity [a.h_pos])
  have hroot := scalar_rootError_lower a hR hU hUB hdim hhlo he
  unfold ScalarData.bisCap
  rw [show 43 * k + 1830 = (9 * k + 376) + (34 * k + 1454) by omega]
  exact halvingsFor_le_scale hR hnum hroot

end BlockFlow.Ipm.Driver
