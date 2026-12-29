import BlockFlow.Approx.Level.AuxBoundsQuality
import BlockFlow.Approx.Fair.Pair

/-!
# Number of residual calls on auxiliary graphs

D26's geometric residual iteration stops once its residual reaches
θδ, where θ=ε/4 and δ=γ is a lower bound on positive capacities. The
auxiliary total capacity is at most 12(B+1)^3. Substituting the inverse
fairness and auxiliary scales bounds the ratio by a polynomial in
B+1, r+8 and logCount B. Its ceiling logarithm is therefore logarithmic
in the size envelope and error exponent.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Envelope of auxiliary total capacity divided by the stopping threshold. -/
def auxIterationRatio (B r : ℕ) : ℕ :=
  48 * (B + 1) ^ 3 * invEpsBound B r * invGammaBound B r

/-- Dyadic call budget envelope for the outer residual iteration. -/
def auxIterationBound (B r : ℕ) : ℕ := 4 * Nat.clog 2 (auxIterationRatio B r)

/-- The fair-pair solver uses one extra call budget unit to ensure positive accuracy denominator. -/
def fairCallsBound (B r : ℕ) : ℕ := auxIterationBound B r + 1

-- Sketch: m+3n≤4(B+1). Each edge bound W+2mW is at most 3(B+1)^2,
-- since W≤B+1 and m≤B, and B+1≥1. Multiply the two inequalities.
theorem Params.auxTotalBound_le (p : Params G c) (B : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) : p.auxTotalBound ≤ 12 * ((B : ℝ) + 1) ^ 3 := by
  let X : ℝ := (B : ℝ) + 1
  have hX1 : 1 ≤ X := by dsimp [X]; linarith [Nat.cast_nonneg (α := ℝ) B]
  have hX0 : 0 ≤ X := by linarith
  have hn' : (n : ℝ) ≤ X := by dsimp [X]; exact_mod_cast (by omega : n ≤ B + 1)
  have hm' : (m : ℝ) ≤ X := by dsimp [X]; exact_mod_cast (by omega : m ≤ B + 1)
  have hcnt : (m : ℝ) + 3 * n ≤ 4 * X := by linarith
  have hmW : (m : ℝ) * p.W ≤ X ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hm' hW p.W_nonneg hX0
  have hW' : p.W ≤ X ^ 2 := hW.trans (by change X ≤ X ^ 2; nlinarith)
  have hE : p.auxEdgeBound ≤ 3 * X ^ 2 := by unfold Params.auxEdgeBound; nlinarith
  have hE0 : 0 ≤ p.auxEdgeBound := add_nonneg p.W_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) p.W_nonneg)
  calc
    p.auxTotalBound ≤ (4 * X) * (3 * X ^ 2) :=
      mul_le_mul hcnt hE hE0 (by positivity)
    _ = _ := by unfold X; ring

-- Sketch: Divide the total-capacity envelope by εγ/4 by multiplying by the
-- two inverse scales. Round to the natural envelope and use monotonicity of
-- the ceiling logarithm. This applies to either auxiliary capacity function.
theorem Params.iterationBudget_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    {k : ℕ} (cap : Fin k → ℝ) (hcap : ∑ e, cap e ≤ p.auxTotalBound) :
    Fair.iterationBudget cap (p.ε / 4) p.γ ≤ auxIterationBound B r := by
  let X : ℝ := (B : ℝ) + 1
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hU : ∑ e, cap e ≤ 12 * X ^ 3 := hcap.trans (p.auxTotalBound_le B hn hm hW)
  have hε := p.invEps_le B r hn hm hW hδ
  have hγ := p.invGamma_le B r hn hm hW hδ
  have hratio : (∑ e, cap e) / ((p.ε / 4) * p.γ) ≤ (auxIterationRatio B r : ℝ) := by
    calc
      _ = 4 * (∑ e, cap e) * (1 / p.ε) * (1 / p.γ) := by
        field_simp [p.ε_pos.ne', p.γ_pos.ne']
      _ ≤ 4 * (12 * X ^ 3) * (invEpsBound B r : ℝ) * (invGammaBound B r : ℝ) := by
        have h₁ := mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 4 by norm_num)
        have hu0 : 0 ≤ 4 * (12 * X ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg hX0 _))
        have h₂ := mul_le_mul h₁ hε (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) p.ε_pos.le) hu0
        exact mul_le_mul h₂ hγ (div_nonneg (by norm_num) p.γ_pos.le)
          (mul_nonneg hu0 (Nat.cast_nonneg _))
      _ = _ := by unfold auxIterationRatio X; push_cast; ring
  unfold Fair.iterationBudget halvingsFor auxIterationBound
  exact Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.ceil_le.mpr hratio))

-- Sketch: Specialize the common budget to the round capacity total, including
-- the additional budget unit of the fair-pair solver.
theorem Params.roundCalls_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (A Ap Ar : Finset (Fin n)) : Fair.calls (p.roundCap A Ap Ar) p.ε p.γ ≤ fairCallsBound B r := by
  unfold Fair.calls fairCallsBound
  exact Nat.succ_le_succ (p.iterationBudget_le_bound B r hn hm hW hδ _ (p.roundCap_total_le A Ap Ar))

-- Sketch: The repair capacity total has exactly the same envelope.
theorem Params.repairCalls_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (A R : Finset (Fin n)) : Fair.calls (p.repairCap A R) p.ε p.γ ≤ fairCallsBound B r := by
  unfold Fair.calls fairCallsBound
  exact Nat.succ_le_succ (p.iterationBudget_le_bound B r hn hm hW hδ _ (p.repairCap_total_le A R))

-- Sketch: The ratio envelope has a factor (B+1)^3, an error-exponent factor
-- (r+8)^6, and a logCount factor to power 13. Bound all three by powers of two;
-- the fixed numerical multiplier is at most 2^160. Since logCount≤2^logCount,
-- the resulting exponent is at most 160+16 logCount+6 clog₂(r+8).
theorem auxIterationBound_polylog (B r : ℕ) :
    auxIterationBound B r ≤ 4 * (160 + 16 * logCount B + 6 * Nat.clog 2 (r + 8)) := by
  let k := Nat.clog 2 (B + 1)
  let l := Nat.clog 2 (r + 8)
  have hX : B + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hR : r + 8 ≤ 2 ^ l := Nat.le_pow_clog (by decide) _
  have hL : logCount B ≤ 2 ^ logCount B := Nat.lt_two_pow_self.le
  have hc : (48 * 18 * 36 * 14976 * 829440 ^ 6 : ℕ) ≤ 2 ^ 160 := by norm_num
  have hratio : auxIterationRatio B r ≤ 2 ^ (160 + 3 * k + 6 * l + 13 * logCount B) := by
    unfold auxIterationRatio
    calc
      _ ≤ 48 * (B + 1) ^ 3 * invEpsBound B r *
          ((36 * 14976 * 829440 ^ 4) * (r + 8) ^ 4 * logCount B ^ 9) :=
        Nat.mul_le_mul_left _ (invGammaBound_polylog B r)
      _ = (48 * 18 * 36 * 14976 * 829440 ^ 6) * (B + 1) ^ 3 * (r + 8) ^ 6 * logCount B ^ 13 := by
        rw [invEpsBound_polylog]; ring
      _ ≤ 2 ^ 160 * (2 ^ k) ^ 3 * (2 ^ l) ^ 6 * (2 ^ logCount B) ^ 13 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_left hX _))
          (Nat.pow_le_pow_left hR _)) (Nat.pow_le_pow_left hL _)
      _ = _ := by
        have he : 3 * k = k * 3 ∧ 6 * l = l * 6 ∧ 13 * logCount B = logCount B * 13 := by
          omega
        rw [he.1, he.2.1, he.2.2]
        simp only [pow_add, pow_mul]
  have hclog := Nat.clog_le_of_le_pow hratio
  unfold auxIterationBound
  apply Nat.mul_le_mul_left 4
  refine hclog.trans ?_
  unfold logCount k l
  omega

-- Sketch: The actual fair-pair budget adds one to the outer call count.
theorem fairCallsBound_polylog (B r : ℕ) :
    fairCallsBound B r ≤ 4 * (160 + 16 * logCount B + 6 * Nat.clog 2 (r + 8)) + 1 :=
  Nat.succ_le_succ (auxIterationBound_polylog B r)

end BlockFlow.Approx.Level
