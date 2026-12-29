import BlockFlow.Impl.Settings.Parameters

/-!
# Preserve the original parameter-size and logarithmic bounds

The smaller target used for rational residual tolerance remains above
the same public inverse-power floor. Consequently the previously
established scalar-plan size and leading work constants apply unchanged.
-/

namespace BlockFlow.Impl.Settings
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle

/-- The rational refinement parameters satisfy the same polynomial
bounds as the mathematical square-root choice. -/
-- Sketch: Use their Valid contract for h and α. The log parameter
-- is unchanged. The smaller target has the required lower bound
-- for the existing tolerance theorem.
theorem params_sizes (R : ℝ) (m k count q d : ℕ) (hR : 2 ≤ R)
    (hm : 0 < m) (hmB : (m : ℝ) ≤ dyadicScale R)
    (hk : k ≤ 169 * scaleBits R)
    (hqB : (q : ℝ) ≤ dyadicScale R ^ d)
    (hNB : (dim m count : ℝ) ≤ dyadicScale R ^ (d + 4)) :
    ParameterSizes (params m k count q) (dyadicScale R) d := by
  let B := dyadicScale R
  let p := params m k count q
  let N : ℝ := dim m count
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hΓ₀ : 1 / B ^ 169 ≤ smallGamma m k := by
    unfold B
    rw [dyadicScale_pow]
    exact smallGamma_lower m k (scaleBits R) hm hk
  have hΓ : 1 / B ^ 169 ≤ gamma m k := hΓ₀.trans (smallGamma_le m k hm).2
  have hΓhi : gamma m k ≤ 50 * (m : ℝ) := by
    unfold gamma
    have ht : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 45 * (m : ℝ) := div_le_self (by positivity) ht
      _ ≤ _ := by linarith
  have hp : p.Valid m (gamma m k) 1 1 q N := params_valid m k count q hm
  have hh := refinement_h_size hB hm0 hmB hΓ hΓhi hp
  have ha := refinement_alpha_size hB (by norm_num : (1 : ℝ) ≤ 1)
    (by linarith : (1 : ℝ) ≤ B) (by norm_num : (0 : ℝ) < 1) le_rfl
    (by simp; linarith : (1 : ℝ)⁻¹ ≤ B) (Nat.cast_nonneg q) hqB hp
  have he : p.ell ≤ B ^ (d + 8) := refinementLog_power hR hmB hNB
  have ha0 : 0 < p.alpha := by linarith [ha.1]
  have he0 : 0 < p.ell := by linarith [hp.ell_lo]
  have hmu := refinement_mu_lower hB ha0 he0 ha.2 he
  refine ⟨hh.1, hh.2, ha.1, ha.2, hp.ell_lo, he, hmu, ?_⟩
  change 1 / B ^ (5 * d + 201) ≤ refinementTolerance m (smallGamma m k) 1 q N
    p.h p.alpha p.ell p.mu
  exact refinement_tolerance_lower hB hm1 hmB hΓ₀ (by norm_num)
    (by linarith : (1 : ℝ) ≤ B) (Nat.cast_nonneg q) hqB
    (Nat.cast_nonneg _) hNB (p.h_pos hp hm0 (lt_of_lt_of_le (by positivity) hΓ))
    hh.2 ha0 ha.2 he0 he hmu

end BlockFlow.Impl.Settings
