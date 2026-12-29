import BlockFlow.Approx.Level.BoundsCounts

/-!
# Explicit quality and scale bounds for the clustering level

LRW §5.4, using D19/D22 constants. Write R=r+8 and L=1+clog₂(B+1).
The round and depth bounds are O(RL²) and O(RL³). The inverse sparsity
parameter is O(R²L⁵), because the D19 sink rate is 52φT. Consequently
per-split mixing costs O(R³L⁷), and the level's simultaneous mixing and
routing cost bounds are O(R⁴L¹⁰) and O(R²L⁵) respectively. Below are
explicit natural-number envelopes for all these quantities, along with
fully quantitative monomial bounds on the envelopes.
-/

namespace BlockFlow.Approx.Level

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Upper envelope of 1/φ. -/
def invPhiBound (B r : ℕ) : ℕ := 208 * (depthBound B r + 1) * roundBound B r

/-- Upper envelope of congestion K for a single split routing. -/
def KBound (B r : ℕ) : ℕ := 4 * roundBound B r + 1

/-- Upper envelope of one repaired mixing guarantee. -/
def mixCostBound (B r : ℕ) : ℕ := 6 * roundBound B r * invPhiBound B r

/-- Level mixing envelope, including the hierarchy's requirement α≥1. -/
def alphaBound (B r : ℕ) : ℕ := max 1 (depthBound B r * mixCostBound B r)

/-- Level routing envelope, including the hierarchy's requirement β≥1. -/
def betaBound (B r : ℕ) : ℕ := max 1 (2 * depthBound B r * KBound B r)

-- Sketch: The factor T cancels in η=52φT, leaving 1/(4(D+1)).
theorem Params.η_formula (p : Params G c) : p.η = 1 / (4 * ((p.depth : ℝ) + 1)) := by
  unfold Params.η Params.φ
  have hT : (0 : ℝ) < p.T := by linarith [p.rounds_real]
  have hD : 0 < (p.depth : ℝ) + 1 := by positivity
  field_simp [hT.ne', hD.ne']; ring

-- Sketch: Since D+1≥1, the sink rate is at most one quarter.
theorem Params.η_le_quarter (p : Params G c) : p.η ≤ 1 / 4 := by
  rw [p.η_formula]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) p.depth])

-- Sketch: Invert the exact sink coefficient and use the depth envelope.
theorem Params.invEta_le (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    1 / p.η ≤ 4 * ((depthBound B r : ℝ) + 1) := by
  rw [p.η_formula, one_div_div, div_one]
  have hD : (p.depth : ℝ) ≤ depthBound B r := by exact_mod_cast p.depth_le_depthBound B r hn hm hW hδ
  linarith

-- Sketch: Invert the chosen sparsity parameter, whose denominator was a product
-- of the positive factors 208, D+1 and T. Substitute both count envelopes.
theorem Params.invPhi_le (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    1 / p.φ ≤ (invPhiBound B r : ℝ) := by
  have hD : (p.depth : ℝ) ≤ depthBound B r := by exact_mod_cast p.depth_le_depthBound B r hn hm hW hδ
  have hT : (p.T : ℝ) ≤ roundBound B r := by exact_mod_cast p.T_le_roundBound B r hn hm hW hδ
  unfold Params.φ invPhiBound
  rw [one_div_div, div_one]
  push_cast
  have hD' : (p.depth : ℝ) + 1 ≤ (depthBound B r : ℝ) + 1 := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hD' (by norm_num)) hT
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one))

-- Sketch: Substitute the round count bound into the exact K=4T+1.
theorem Params.K_le_KBound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    p.K ≤ (KBound B r : ℝ) := by
  have hT : (p.T : ℝ) ≤ roundBound B r := by exact_mod_cast p.T_le_roundBound B r hn hm hW hδ
  unfold Params.K KBound
  push_cast
  linarith

-- Sketch: Since φ≤1/36, 1+24φ≤2. Also T≥3 implies 2≤2T/φ. Thus
-- mixCost=2+(1+24φ)2T/φ≤6T/φ. Apply the T and inverse-φ envelopes.
theorem Params.mixCost_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    p.mixCost ≤ (mixCostBound B r : ℝ) := by
  have hφ := p.φ_le_loss.trans p.loss_le
  have hcoef : 1 + 24 * p.φ ≤ 2 := by linarith
  have hT : (p.T : ℝ) ≤ roundBound B r := by exact_mod_cast p.T_le_roundBound B r hn hm hW hδ
  have h2 : (2 : ℝ) ≤ 2 * p.T / p.φ := by
    rw [le_div_iff₀ p.φ_pos]
    linarith [p.rounds_real]
  unfold Params.mixCost mixCostBound
  calc
    _ ≤ 2 + 2 * (2 * p.T / p.φ) := add_le_add_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity)) 2
    _ ≤ 3 * (2 * p.T / p.φ) := by linarith
    _ = 6 * p.T * (1 / p.φ) := by ring
    _ ≤ _ := by
      push_cast
      exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num))
        (p.invPhi_le B r hn hm hW hδ) (div_nonneg (by norm_num) p.φ_pos.le) (by positivity)

-- Sketch: The simultaneous mixing certificate at the root multiplies per-split
-- mixing cost by the depth. Enlarge to at least one for the hierarchy contract.
theorem Params.alpha_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    max 1 ((p.depth : ℝ) * p.mixCost) ≤ (alphaBound B r : ℝ) := by
  unfold alphaBound
  push_cast
  apply max_le_max le_rfl
  exact mul_le_mul (by exact_mod_cast p.depth_le_depthBound B r hn hm hW hδ)
    (p.mixCost_le_bound B r hn hm hW hδ) p.mixCost_pos.le (Nat.cast_nonneg _)

-- Sketch: The root routing certificate costs at most 2DK; substitute both
-- envelopes, then enlarge to at least one for the hierarchy contract.
theorem Params.beta_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    max 1 (2 * (p.depth : ℝ) * p.K) ≤ (betaBound B r : ℝ) := by
  unfold betaBound
  push_cast
  apply max_le_max le_rfl
  have hD : (p.depth : ℝ) ≤ depthBound B r := by exact_mod_cast p.depth_le_depthBound B r hn hm hW hδ
  exact mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num))
    (p.K_le_KBound B r hn hm hW hδ) p.K_pos.le (by positivity)

-- Sketch: depthBound is positive, so depthBound+1≤2·depthBound. Expanding
-- the exact count envelopes gives the fifth-power logarithmic bound.
theorem invPhiBound_polylog (B r : ℕ) :
    invPhiBound B r ≤ 14976 * 829440 ^ 2 * (r + 8) ^ 2 * logCount B ^ 5 := by
  have hD : 0 < depthBound B r := by
    unfold depthBound
    have hT := roundBound_ge B r
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (logCount_pos B)
  unfold invPhiBound
  calc
    _ ≤ 208 * (2 * depthBound B r) * roundBound B r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by unfold depthBound roundBound; ring

-- Sketch: Multiply the inverse sparsity envelope by six times the quadratic round
-- envelope and expand the resulting seventh-power logarithmic bound.
theorem mixCostBound_polylog (B r : ℕ) :
    mixCostBound B r ≤ 89856 * 829440 ^ 3 * (r + 8) ^ 3 * logCount B ^ 7 := by
  unfold mixCostBound
  calc
    _ ≤ 6 * roundBound B r * (14976 * 829440 ^ 2 * (r + 8) ^ 2 * logCount B ^ 5) :=
      Nat.mul_le_mul_left _ (invPhiBound_polylog B r)
    _ = _ := by unfold roundBound; ring

-- Sketch: The final mixing bound is the product of the cubic depth and the
-- seventh-power mixing-cost envelopes; its upper monomial is at least one.
theorem alphaBound_polylog (B r : ℕ) :
    alphaBound B r ≤ 3234816 * 829440 ^ 4 * (r + 8) ^ 4 * logCount B ^ 10 := by
  unfold alphaBound
  apply max_le
  · have hR : 0 < r + 8 := by omega
    have hL := logCount_pos B
    exact Nat.succ_le_of_lt (by positivity)
  · calc
      _ ≤ depthBound B r * (89856 * 829440 ^ 3 * (r + 8) ^ 3 * logCount B ^ 7) :=
        Nat.mul_le_mul_left _ (mixCostBound_polylog B r)
      _ = _ := by unfold depthBound roundBound; ring

-- Sketch: KBound≤5 roundBound, since roundBound≥1. Multiply by twice the cubic
-- depth envelope, and include the hierarchy's lower bound one.
theorem betaBound_polylog (B r : ℕ) :
    betaBound B r ≤ 360 * 829440 ^ 2 * (r + 8) ^ 2 * logCount B ^ 5 := by
  unfold betaBound
  apply max_le
  · have hR : 0 < r + 8 := by omega
    have hL := logCount_pos B
    exact Nat.succ_le_of_lt (by positivity)
  · have hK : KBound B r ≤ 5 * roundBound B r := by
      unfold KBound
      have hT := roundBound_ge B r
      omega
    calc
      _ ≤ 2 * depthBound B r * (5 * roundBound B r) := Nat.mul_le_mul_left _ hK
      _ = _ := by unfold depthBound roundBound; ring

end BlockFlow.Approx.Level
