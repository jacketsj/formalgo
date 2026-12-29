import BlockFlow.Ipm.Driver.RefineParameters
import BlockFlow.Gen.Dyadic

/-!
# L5: explicit refinement parameter choice

Paper Lemma 2.2 and §5.2. Choose the mathematical scales h and α at
their stated lower bounds, a logarithmic ℓ dominating both logarithm
conditions of A3c, and the minimum of five positive residual
tolerances. The contract also allows dyadic approximations of the
scales satisfying the same bounds.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Ipm.Saddle

/-- A logarithm parameter sufficient for the progress and residual bounds. -/
noncomputable def refinementLog (m N : ℝ) : ℕ := max 100 (scaleBits (1 + 1300 * m + N))

/-- The logarithm parameter meets both logarithm inequalities in A3c. -/
-- Sketch: The power 2^ℓ dominates 1+1300m+N and ℓ; hence its square
-- dominates 1+1300mℓ+N.
theorem refinementLog_bounds {m N : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N) :
    100 ≤ (refinementLog m N : ℝ) ∧
      Real.logb 2 (1 + 300 * m) ≤ (refinementLog m N : ℝ) ∧
      Real.logb 2 (1 + 1300 * m * refinementLog m N + N) ≤ 2 * (refinementLog m N : ℝ) := by
  let ell := refinementLog m N
  have he100 : 100 ≤ ell := le_max_left _ _
  have he1 : (1 : ℝ) ≤ ell := by exact_mod_cast (show 1 ≤ ell by omega)
  have hp : 1 + 1300 * m + N ≤ (2 : ℝ) ^ ell := by
    apply (le_dyadicScale (1 + 1300 * m + N)).trans
    unfold dyadicScale
    exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have hpow : (ell : ℝ) ≤ (2 : ℝ) ^ ell := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := ell))
  have hlog_m : Real.logb 2 (1 + 300 * m) ≤ Real.logb 2 ((2 : ℝ) ^ ell) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hbound : 1 + 1300 * m * ell + N ≤ ((2 : ℝ) ^ ell) ^ 2 := by
    calc
      1 + 1300 * m * ell + N ≤ (1 + 1300 * m + N) * ell := by
        nlinarith [mul_nonneg hN (sub_nonneg.mpr he1)]
      _ ≤ (2 : ℝ) ^ ell * (2 : ℝ) ^ ell :=
        mul_le_mul hp hpow (by positivity) (by positivity)
      _ = _ := by ring
  have hlog_N : Real.logb 2 (1 + 1300 * m * ell + N) ≤
      Real.logb 2 (((2 : ℝ) ^ ell) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hbound
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_m
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_N
  exact ⟨by exact_mod_cast he100, hlog_m, by simpa using hlog_N⟩

/-- Common residual tolerance guaranteeing every numerical condition of A3c. -/
noncomputable def refinementTolerance (m Γ L q N h α ell mu : ℝ) : ℝ :=
  min (mu / 2)
    (min (Γ / (20 * α * h ^ 2 * (N + 300 * m)))
      (min (mu / (N + 300 * m))
        (min (Real.sqrt (m * Γ) / (8 * α * h * (3 * m + h * (1300 * m * ell))))
          ((1 / 1000000) / ((4 + 4 * q) * L)))))

/-- The chosen residual tolerance is positive and meets the five residual
conditions of A3c. -/
-- Sketch: Each denominator is positive. The minimum is no larger than
-- each of the five thresholds; multiply by its positive denominator.
theorem refinementTolerance_bounds {m Γ L q N h α ell mu : ℝ}
    (hm : 0 < m) (hΓ : 0 < Γ) (hL : 0 < L) (hq : 0 ≤ q) (hN : 0 ≤ N)
    (hh : 0 < h) (ha : 0 < α) (hell : 0 < ell) (hmu : 0 < mu) :
    let eta := refinementTolerance m Γ L q N h α ell mu
    0 < eta ∧ 2 * eta ≤ mu ∧
      α * h ^ 2 * eta * (N + 300 * m) ≤ Γ / 20 ∧ eta * (N + 300 * m) ≤ mu ∧
      α * h * eta * (3 * m + h * (1300 * m * ell)) ≤ Real.sqrt (m * Γ) / 8 ∧
      (4 + 4 * q) * L * eta ≤ 1 / 1000000 := by
  let e := refinementTolerance m Γ L q N h α ell mu
  have hd1 : 0 < N + 300 * m := by positivity
  have hd2 : 0 < 20 * α * h ^ 2 * (N + 300 * m) := by positivity
  have hd3 : 0 < 8 * α * h * (3 * m + h * (1300 * m * ell)) := by positivity
  have hd4 : 0 < (4 + 4 * q) * L := by positivity
  have he0 : 0 < e := by
    unfold e refinementTolerance
    repeat apply lt_min
    all_goals positivity
  have he1 : e ≤ mu / 2 := min_le_left _ _
  have he2 : e ≤ Γ / (20 * α * h ^ 2 * (N + 300 * m)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ mu / (N + 300 * m) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he4 : e ≤ Real.sqrt (m * Γ) / (8 * α * h * (3 * m + h * (1300 * m * ell))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have he5 : e ≤ (1 / 1000000) / ((4 + 4 * q) * L) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ hd2] at he2
  rw [le_div_iff₀ hd1] at he3
  rw [le_div_iff₀ hd3] at he4
  rw [le_div_iff₀ hd4] at he5
  exact ⟨he0, by linarith, by nlinarith only [he2], he3,
    by nlinarith only [he4], by nlinarith only [he5]⟩

/-- Explicit mathematical choice of the L5 parameters at the trimmed scale. -/
noncomputable def chosenRefineParameters (m Γ L ε q N : ℝ) : RefineParameters :=
  let h := Real.sqrt (Γ / m)
  let α := (4 + 4 * q) * L / Real.sqrt ε
  let ell : ℝ := refinementLog m N
  let mu := kappa / (α * ell ^ 3)
  ⟨h, α, ell, refinementTolerance m Γ L q N h α ell mu⟩

/-- The chosen parameters satisfy the refinement contract. -/
-- Sketch: h and α equal their lower bounds. Use the two logarithm
-- bounds and the tolerance bounds for the remaining conditions.
theorem chosen_refine_parameters_valid {m Γ L ε q N : ℝ}
    (hm : 0 < m) (hΓ : 0 < Γ) (hL : 1 ≤ L) (hε0 : 0 < ε)
    (hq : 0 ≤ q) (hN : 0 ≤ N) :
    (chosenRefineParameters m Γ L ε q N).Valid m Γ L ε q N := by
  let p := chosenRefineParameters m Γ L ε q N
  have hlog := refinementLog_bounds hm.le hN
  have hh : 0 < p.h := Real.sqrt_pos.mpr (div_pos hΓ hm)
  have ha : 0 < p.alpha := by
    change 0 < (4 + 4 * q) * L / Real.sqrt ε
    positivity
  have hell : 0 < p.ell := by
    change 0 < (refinementLog m N : ℝ)
    linarith [hlog.1]
  have hmu : 0 < p.mu := by
    unfold RefineParameters.mu kappa
    positivity
  have ht := refinementTolerance_bounds hm hΓ (by linarith : 0 < L) hq hN hh ha hell hmu
  exact ⟨le_rfl, by change p.h ≤ 2 * p.h; linarith, le_rfl,
    by change p.alpha ≤ 2 * p.alpha; linarith,
    hlog.1, hlog.2.1, hlog.2.2, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2⟩

end BlockFlow.Ipm.Driver
