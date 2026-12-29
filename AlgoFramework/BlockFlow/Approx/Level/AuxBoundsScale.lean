import BlockFlow.Approx.Level.AuxCapacity
import BlockFlow.Approx.Level.AuxQuality
import BlockFlow.Approx.Level.BoundsFamily

/-!
# Inverse auxiliary scales and the (⋆) coefficient envelope

From the level parameters in LRW §5, ε=1/(18T²) and γ=εφ/2. Thus their
inverse scales obey polynomial bounds in r+8 and the ceiling-logarithm
factor of B+1. Both (⋆) coefficients are bounded by 2T+2DK+2, since
the coefficient of the Diamond term is at most one in each branch.
-/

namespace BlockFlow.Approx.Level

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Inverse fairness tolerance envelope. -/
def invEpsBound (B r : ℕ) : ℕ := 18 * roundBound B r ^ 2

/-- Inverse auxiliary capacity scale envelope. -/
def invGammaBound (B r : ℕ) : ℕ := 2 * invEpsBound B r * invPhiBound B r

/-- Common envelope of the round and repair (⋆) coefficients. -/
def auxβBound (B r : ℕ) : ℕ := 2 * roundBound B r + 2 * depthBound B r * KBound B r + 2

-- Sketch: Fairness tolerance is 1/(18T²), shared by all calls. Substitute
-- the established round bound.
theorem Params.invEps_le (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    1 / p.ε ≤ (invEpsBound B r : ℝ) := by
  have hT : (p.T : ℝ) ≤ roundBound B r := by exact_mod_cast p.T_le_roundBound B r hn hm hW hδ
  change 1 / (1 / (18 * (p.T : ℝ) ^ 2)) ≤ _
  rw [one_div_div, div_one]
  unfold invEpsBound
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hT _) (by norm_num)

-- Sketch: The inverse scale is exactly twice the product of the inverse
-- fairness and sparsity tolerances, both already bounded.
theorem Params.invGamma_le (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    1 / p.γ ≤ (invGammaBound B r : ℝ) := by
  have he : 1 / p.γ = 2 * (1 / p.ε) * (1 / p.φ) := by
    unfold Params.γ
    field_simp [p.ε_pos.ne', p.φ_pos.ne']
  rw [he]
  unfold invGammaBound
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_left (p.invEps_le B r hn hm hW hδ) (by norm_num))
    (p.invPhi_le B r hn hm hW hδ) (by exact div_nonneg (by norm_num) p.φ_pos.le) (by positivity)

-- Sketch: The coefficient 14φ+γ is at most one by γ≤φ≤1/36.
theorem Params.roundβ_le (p : Params G c) : p.roundβ ≤ 2 * p.T + 2 * p.depth * p.K + 2 := by
  have hp : p.φ ≤ 1 / 36 := p.φ_le_loss.trans p.loss_le
  have hcoef : 14 * p.φ + p.γ ≤ 1 := by linarith [p.γ_le_phi]
  have hk : 0 ≤ 2 * (p.depth : ℝ) * p.K := mul_nonneg (by positivity) p.K_pos.le
  have h := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 2 * (p.depth : ℝ) * p.K + 2 by linarith)
  unfold Params.roundβ
  exact max_le (by linarith [p.rounds_real]) (by linarith [p.rounds_real])

-- Sketch: The game certificate coefficient 26φT equals η/2≤1/8.
-- The remaining 13φ+γ is at most 14/36, so the whole coefficient is ≤1.
theorem Params.repairβ_le (p : Params G c) : p.repairβ ≤ 2 * p.T + 2 * p.depth * p.K + 2 := by
  have hp : p.φ ≤ 1 / 36 := p.φ_le_loss.trans p.loss_le
  have hη := p.η_le_quarter
  unfold Params.η at hη
  have hcoef : 26 * p.φ * p.T + 13 * p.φ + p.γ ≤ 1 := by nlinarith [p.γ_le_phi]
  have hk : 0 ≤ 2 * (p.depth : ℝ) * p.K := mul_nonneg (by positivity) p.K_pos.le
  have h := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 2 * (p.depth : ℝ) * p.K + 2 by linarith)
  unfold Params.repairβ
  exact max_le (by linarith [p.rounds_real]) (by linarith)

-- Sketch: Substitute the round, depth, and K envelopes in the common bound.
theorem Params.auxβCommon_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    2 * p.T + 2 * p.depth * p.K + 2 ≤ (auxβBound B r : ℝ) := by
  have hT : (p.T : ℝ) ≤ roundBound B r := by exact_mod_cast p.T_le_roundBound B r hn hm hW hδ
  have hD : (p.depth : ℝ) ≤ depthBound B r := by exact_mod_cast p.depth_le_depthBound B r hn hm hW hδ
  have hK := p.K_le_KBound B r hn hm hW hδ
  unfold auxβBound
  push_cast
  have hT2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ (2 : ℝ) by norm_num)
  have hD2 := mul_le_mul_of_nonneg_left hD (show 0 ≤ (2 : ℝ) by norm_num)
  have hprod := mul_le_mul hD2 hK p.K_pos.le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _))
  linarith only [hT2, hprod]

-- Sketch: The round coefficient is dominated by the common (⋆) envelope.
theorem Params.roundβ_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    p.roundβ ≤ (auxβBound B r : ℝ) := p.roundβ_le.trans (p.auxβCommon_le_bound B r hn hm hW hδ)

-- Sketch: The repair coefficient obeys the same bound.
theorem Params.repairβ_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    p.repairβ ≤ (auxβBound B r : ℝ) := p.repairβ_le.trans (p.auxβCommon_le_bound B r hn hm hW hδ)

-- Sketch: Expand the square of the explicit quadratic round envelope.
theorem invEpsBound_polylog (B r : ℕ) : invEpsBound B r = 18 * 829440 ^ 2 * (r + 8) ^ 2 * logCount B ^ 4 := by
  unfold invEpsBound roundBound
  ring

-- Sketch: The inverse sparsity envelope has a fifth-power logarithmic bound.
-- Multiplying it by twice the inverse fairness tolerance increases the exponent to nine.
theorem invGammaBound_polylog (B r : ℕ) :
    invGammaBound B r ≤ (36 * 14976 * 829440 ^ 4) * (r + 8) ^ 4 * logCount B ^ 9 := by
  unfold invGammaBound
  calc
    _ ≤ 2 * invEpsBound B r * (14976 * 829440 ^ 2 * (r + 8) ^ 2 * logCount B ^ 5) :=
      Nat.mul_le_mul_left _ (invPhiBound_polylog B r)
    _ = _ := by rw [invEpsBound_polylog]; ring

-- Sketch: KBound≤5 roundBound. The lower-order 2T+2 term is at most
-- 4T² logCount, so the common envelope has a fifth-power logarithmic bound.
theorem auxβBound_polylog (B r : ℕ) :
    auxβBound B r ≤ (364 * 829440 ^ 2) * (r + 8) ^ 2 * logCount B ^ 5 := by
  have hT := roundBound_ge B r
  have hL : 1 ≤ logCount B := logCount_pos B
  have hK : KBound B r ≤ 5 * roundBound B r := by unfold KBound; omega
  have hsmall : 2 * roundBound B r + 2 ≤ 4 * roundBound B r ^ 2 * logCount B := by
    calc
      _ ≤ 4 * roundBound B r := by omega
      _ = 4 * roundBound B r * 1 * 1 := by ring
      _ ≤ 4 * roundBound B r * roundBound B r * logCount B :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hL
      _ = _ := by ring
  unfold auxβBound
  calc
    _ = (2 * roundBound B r + 2) + 2 * depthBound B r * KBound B r := by ring
    _ ≤ 4 * roundBound B r ^ 2 * logCount B + 2 * depthBound B r * (5 * roundBound B r) :=
      Nat.add_le_add hsmall (Nat.mul_le_mul_left _ hK)
    _ = _ := by unfold depthBound roundBound; ring

end BlockFlow.Approx.Level
