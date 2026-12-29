import BlockFlow.Ipm.Driver.ToleranceSize
import BlockFlow.MaxFlow.Online.Sampling

/-!
# Rational refinement parameters for the singleton reduction

The actual trimmed target is Γ=45m/2^k. The dyadic step
h=7/2^(⌊k/2⌋) satisfies the interval in A3c for either parity of k.
Use Γ₀=mh²/4 in the residual tolerance. This smaller positive
target has rational square root √(mΓ₀)=mh/2 and retains the
inverse-polynomial parameter bounds needed by the existing solver.
-/

namespace BlockFlow.Impl.Settings

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle
open BlockFlow.Approx.Level BlockFlow.Impl.Sampling

/-- Trimmed target from public countdown and scale bits. -/
noncomputable def gamma (m k : ℕ) : ℝ := 45 * (m : ℝ) / 2 ^ k

/-- A rational dyadic choice in the permitted step-size interval. -/
noncomputable def step (k : ℕ) : ℝ := 7 / 2 ^ (k / 2)

/-- The target used inside the smaller rational tolerance. -/
noncomputable def smallGamma (m k : ℕ) : ℝ := m * step k ^ 2 / 4

/-- The proof-only shape dimension equals the integer dimension used
by the singleton solver. -/
def dim (m count : ℕ) : ℕ := 4 * m + count

/-- Rational parameter model, independent of scalar state and cuts. -/
noncomputable def params (m k count q : ℕ) : RefineParameters :=
  let h := step k
  let α : ℝ := 4 + 4 * (q : ℝ)
  let d : ℝ := dim m count
  let e : ℝ := refinementLog m d
  let mu := kappa / (α * e ^ 3)
  ⟨h, α, e, refinementTolerance m (smallGamma m k) 1 q d h α e mu⟩

/-- The dyadic step meets the exact lower and upper step bounds. -/
-- Sketch: Separate the parity of k and compare the squares
-- 45, 49, 90, and 180 after clearing the common power of two.
theorem step_interval (k : ℕ) : Real.sqrt (45 / (2 : ℝ) ^ k) ≤ step k ∧
    step k ≤ 2 * Real.sqrt (45 / (2 : ℝ) ^ k) := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hpow : (2 : ℝ) ^ k = (2 ^ (k / 2)) ^ 2 * 2 ^ (k % 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hpos : 0 < step k := by unfold step; positivity
  have hsq : (45 / (2 : ℝ) ^ k) ≤ step k ^ 2 ∧
      step k ^ 2 ≤ 4 * (45 / (2 : ℝ) ^ k) := by
    unfold step
    rw [hpow, div_pow]
    rcases hk with hk | hk <;>
      rw [hk] <;> norm_num <;>
      constructor <;> (try rw [← mul_div_assoc]) <;> (apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr <;> nlinarith [sq_nonneg ((2 : ℝ) ^ (k / 2))])
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 45 / (2 : ℝ) ^ k)
  constructor
  · exact (Real.sqrt_le_iff.mpr ⟨hpos.le, hsq.1⟩)
  · nlinarith [hs, hsq.2, Real.sqrt_nonneg (45 / (2 : ℝ) ^ k),
      sq_nonneg (2 * Real.sqrt (45 / (2 : ℝ) ^ k) - step k)]

/-- The smaller target is positive and fits the actual trimmed target. -/
-- Sketch: Square the step's upper bound and multiply by m/4.
theorem smallGamma_le (m k : ℕ) (hm : 0 < m) :
    0 < smallGamma m k ∧ smallGamma m k ≤ gamma m k := by
  have h := (step_interval k).2
  have h2 := pow_le_pow_left₀ (by unfold step; positivity) h 2
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 45 / (2 : ℝ) ^ k)
  have hsq : step k ^ 2 ≤ 4 * (45 / (2 : ℝ) ^ k) := by nlinarith only [h2, hs]
  unfold smallGamma gamma
  refine ⟨by unfold step; positivity, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) m)
  calc
    _ ≤ (m : ℝ) * (4 * (45 / (2 : ℝ) ^ k)) / 4 :=
      div_le_div_of_nonneg_right hh (by norm_num)
    _ = _ := by ring

/-- The residual numerator for the smaller target is rational. -/
-- Sketch: Rewrite mΓ₀ as the square of the positive mh/2.
theorem sqrt_smallGamma (m k : ℕ) :
    Real.sqrt ((m : ℝ) * smallGamma m k) = m * step k / 2 := by
  rw [smallGamma, show (m : ℝ) * (m * step k ^ 2 / 4) =
      (m * step k / 2) ^ 2 by ring]
  exact Real.sqrt_sq (by unfold step; positivity)

/-- The rational parameters obey the complete existing refinement contract. -/
-- Sketch: The step meets its interval; α and ℓ keep their previous
-- choices. Apply the tolerance inequalities for Γ₀ and weaken
-- the two Γ-dependent upper bounds to the actual target Γ.
theorem params_valid (m k count q : ℕ) (hm : 0 < m) :
    (params m k count q).Valid m (gamma m k) 1 1 q (dim m count) := by
  let p := params m k count q
  let Γ := gamma m k
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hΓ := smallGamma_le m k hm
  have hh := step_interval k
  have heq : Γ / (m : ℝ) = 45 / 2 ^ k := by
    unfold Γ gamma
    field_simp
  have hlog := refinementLog_bounds hm0.le (Nat.cast_nonneg (α := ℝ) (dim m count))
  have hh0 : 0 < p.h := by change 0 < step k; unfold step; positivity
  have ha0 : 0 < p.alpha := by change 0 < 4 + 4 * (q : ℝ); positivity
  have he0 : 0 < p.ell := by change 0 < (refinementLog m (dim m count) : ℝ); linarith [hlog.1]
  have hmu0 : 0 < p.mu := by unfold RefineParameters.mu kappa; positivity
  have ht := refinementTolerance_bounds hm0 hΓ.1 (by norm_num : (0 : ℝ) < 1)
    (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) (dim m count)) hh0 ha0 he0 hmu0
  have htol : p.eta = refinementTolerance m (smallGamma m k) 1 q (dim m count)
      p.h p.alpha p.ell p.mu := rfl
  rw [← htol] at ht
  refine ⟨?_, ?_, ?_, ?_, hlog.1, hlog.2.1, hlog.2.2, ht.1, ht.2.1,
    ht.2.2.1.trans (by linarith [hΓ.2]), ht.2.2.2.1, ?_, ht.2.2.2.2.2⟩
  · rw [heq]; exact hh.1
  · rw [heq]; exact hh.2
  · change (4 + 4 * (q : ℝ)) * 1 / Real.sqrt 1 ≤ 4 + 4 * (q : ℝ)
    simp
  · change 4 + 4 * (q : ℝ) ≤ 2 * ((4 + 4 * q) * 1 / Real.sqrt 1)
    simp; linarith [Nat.cast_nonneg (α := ℝ) q]
  · refine ht.2.2.2.2.1.trans ?_
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΓ.2 hm0.le)) (by norm_num)

/-- For the active countdown, the smaller target retains B⁻¹⁶⁹. -/
-- Sketch: The denominator squared is at most 2^(169e),
-- while the numerator 49m/4 is at least one.
theorem smallGamma_lower (m k e : ℕ) (hm : 0 < m) (hk : k ≤ 169 * e) :
    1 / (2 : ℝ) ^ (169 * e) ≤ smallGamma m k := by
  have hden : ((2 : ℝ) ^ (k / 2)) ^ 2 ≤ (2 : ℝ) ^ (169 * e) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold smallGamma step
  rw [div_pow]
  have h : 1 / (2 : ℝ) ^ (169 * e) ≤ 1 / ((2 : ℝ) ^ (k / 2)) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hden
  calc
    _ ≤ 1 / ((2 : ℝ) ^ (k / 2)) ^ 2 := h
    _ ≤ (m : ℝ) * (7 ^ 2 / ((2 : ℝ) ^ (k / 2)) ^ 2) / 4 := by
      field_simp
      linarith

end BlockFlow.Impl.Settings
