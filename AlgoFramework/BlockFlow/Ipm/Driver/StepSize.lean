import BlockFlow.Ipm.Driver.ChosenSchedule
import BlockFlow.Ipm.Driver.DimensionSize

/-!
# L5: sizes of the refinement step and conditioning parameters

Paper §§2, 4 and 5.2. The finite stage schedule supplies an
inverse-polynomial lower bound on Γ. The refinement scale h
therefore stays above an inverse polynomial. The leading
conditioning factor is bounded by the prescribed α interval,
and by an explicit power of the data scale when the cut quality
also has a polynomial bound.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Gen

variable {I : BlockInstance}

/-- The scheduled untrimmed accuracy budget lies between B⁻¹⁶⁹ and 9m. -/
-- Sketch: The number of halvings cannot exceed the full stage budget,
-- whose power of two is B¹⁶⁹.
theorem chosen_gamma_bounds {f0 : Fin I.m → ℝ} {L R : ℝ} (hR : 2 ≤ R)
    (hm : 1 ≤ (I.m : ℝ)) (r : ℕ) :
    1 / dyadicScale R ^ 169 ≤ (chosenSchedule I f0 L R).gamma r ∧
      (chosenSchedule I f0 L R).gamma r ≤ 9 * I.m := by
  let a := chosenSchedule I f0 L R
  have hB := hR.trans (le_dyadicScale R)
  have hB0 : 0 < dyadicScale R := by linarith
  have hpow : (2 : ℝ) ^ (a.refinements - r) ≤ dyadicScale R ^ 169 := by
    rw [dyadicScale_pow]
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  change 1 / dyadicScale R ^ 169 ≤ 9 * (I.m : ℝ) / 2 ^ (a.refinements - r) ∧
    9 * (I.m : ℝ) / 2 ^ (a.refinements - r) ≤ 9 * I.m
  constructor
  · calc
      1 / dyadicScale R ^ 169 ≤ 9 * I.m / dyadicScale R ^ 169 :=
        div_le_div_of_nonneg_right (by linarith) (pow_nonneg hB0.le _)
      _ ≤ 9 * I.m / 2 ^ (a.refinements - r) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  · exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

/-- The inflated accuracy budget used by the saddle solve also has an
inverse-polynomial lower bound. -/
-- Sketch: The active invariant fixes Γ to gamma(r); the trim multiplies it by five.
theorem active_trimmed_gamma_bounds {f0 : Fin I.m → ℝ} {L ε R : ℝ}
    (hR : 2 ≤ R) (hm : 1 ≤ (I.m : ℝ))
    {p : Phase} {r : ℕ} {s : IpmState I}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} (hs : ActiveInv (chosenSchedule I f0 L R) gC ε p r s)
    (lam : Fin I.J → ℝ) :
    1 / dyadicScale R ^ 169 ≤ (trimState s lam).Γ ∧
      (trimState s lam).Γ ≤ 50 * I.m := by
  have h := chosen_gamma_bounds (f0 := f0) (L := L) hR hm r
  change 1 / dyadicScale R ^ 169 ≤ 5 * s.Γ ∧ 5 * s.Γ ≤ 50 * I.m
  rw [hs.gamma_eq]
  have hB : 0 < dyadicScale R := by linarith [hR.trans (le_dyadicScale R)]
  have hlo : 0 ≤ 1 / dyadicScale R ^ 169 := by positivity
  exact ⟨by linarith [h.1], by linarith [h.2, hm]⟩

/-- The refinement step h is at least B⁻⁸⁵ and at most 15. -/
-- Sketch: Γ/m≥B⁻¹⁷⁰ and Γ/m≤50. Apply the square-root interval in Valid.
theorem refinement_h_size {p : RefineParameters} {B m Γ L ε q N : ℝ}
    (hB : 2 ≤ B) (hm : 0 < m) (hmB : m ≤ B)
    (hΓ : 1 / B ^ 169 ≤ Γ) (hΓhi : Γ ≤ 50 * m)
    (hp : p.Valid m Γ L ε q N) :
    1 / B ^ 85 ≤ p.h ∧ p.h ≤ 15 := by
  have hB0 : 0 < B := by linarith
  have hratio : 1 / B ^ 170 ≤ Γ / m :=
    div_ge_inv_power (a := 169) (b := 1) hB0 hm hΓ (by simpa using hmB)
  have hlo : 1 / B ^ 85 ≤ Real.sqrt (Γ / m) := by
    calc
      1 / B ^ 85 = Real.sqrt (1 / B ^ 170) := by
        rw [show 1 / B ^ 170 = (1 / B ^ 85) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.sqrt_le_sqrt hratio
  have hhi : Real.sqrt (Γ / m) ≤ 15 / 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hm]
    nlinarith only [hΓhi, hm]
  exact ⟨hlo.trans hp.h_lo, by linarith [hp.h_hi]⟩

/-- The refinement conditioning coefficient is bounded by B^(k+6)
when L, ε⁻¹ and q have the indicated data-scale bounds. -/
-- Sketch: √ε≥ε for ε≤1, so its reciprocal is ≤B. Bound
-- 4+4q≤B^(k+3), multiply by L≤B and the reciprocal of √ε,
-- and use the factor-two α allowance.
theorem refinement_alpha_size {p : RefineParameters} {B m Γ L ε q N : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hL : 1 ≤ L) (hLB : L ≤ B)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεB : ε⁻¹ ≤ B)
    (hq : 0 ≤ q) (hqB : q ≤ B ^ k) (hp : p.Valid m Γ L ε q N) :
    1 ≤ p.alpha ∧ p.alpha ≤ B ^ (k + 6) := by
  have hB0 : 0 ≤ B := by linarith
  have hBk : 1 ≤ B ^ k := one_le_pow₀ (by linarith)
  have hsqrt0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsqrt1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hεsqrt : ε ≤ Real.sqrt ε := by
    have hh := mul_le_mul_of_nonneg_right hsqrt1 hsqrt0.le
    rw [← pow_two, Real.sq_sqrt hε0.le, one_mul] at hh
    exact hh
  have hsqrtB : 1 / Real.sqrt ε ≤ B := by
    exact (one_div_le_one_div_of_le hε0 hεsqrt).trans (by simpa only [one_div] using hεB)
  have h8 : (8 : ℝ) ≤ B ^ 3 := constant_le_power hB (by norm_num)
  have hβ : 4 + 4 * q ≤ B ^ (k + 3) := calc
    4 + 4 * q ≤ B ^ k * 8 := by linarith only [hqB, hBk]
    _ ≤ B ^ k * B ^ 3 := mul_le_mul_of_nonneg_left h8 (pow_nonneg hB0 _)
    _ = _ := by rw [pow_add]
  have hβL : (4 + 4 * q) * L ≤ B ^ (k + 4) :=
    mul_le_power (a := k + 3) (b := 1) hB0 hβ (by simpa using hLB) (by linarith)
  have hβLs : (4 + 4 * q) * L * (1 / Real.sqrt ε) ≤ B ^ (k + 5) :=
    mul_le_power (a := k + 4) (b := 1) hB0 hβL (by simpa using hsqrtB) (by positivity)
  refine ⟨p.alpha_ge_one hp hL hε0 hε1 hq, hp.alpha_hi.trans ?_⟩
  calc
    2 * ((4 + 4 * q) * L / Real.sqrt ε) =
        (4 + 4 * q) * L * (1 / Real.sqrt ε) * 2 := by ring
    _ ≤ B ^ (k + 5) * B := mul_le_mul hβLs hB (by norm_num) (pow_nonneg hB0 _)
    _ = _ := by rw [← pow_succ]

end BlockFlow.Ipm.Driver
