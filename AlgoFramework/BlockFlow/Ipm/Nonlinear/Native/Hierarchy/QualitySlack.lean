import BlockFlow.Approx.Level.BoundsFamily
import BlockFlow.Approx.Level.Provider

/-! # Spare capacity-approximation allowance in the public quality

The explicit mixing estimate was enlarged to six times the round
count divided by the sparsity parameter. The exact mixing constant
leaves enough allowance for approximating capacities by a factor of
two, also when the recursion depth vanishes.
-/
namespace BlockFlow.Approx.Level

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

-- Sketch: The minimum count is three and the sparsity is at
-- most 1/(208 T). Substituting into the exact mixing constant
-- covers the additive term and the extra 24 φ factor twice.
theorem Params.twice_mixCost_le (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ)+1) (hδ : p.δ = 1/((B:ℝ)+1)^r) :
    2*p.mixCost ≤ (mixCostBound B r : ℝ) := by
  have hT0 := p.rounds_real
  have hφ := p.φ_pos
  have hφ' : p.φ ≤ 1/72 := by
    unfold Params.φ
    apply one_div_le_one_div_of_le (by norm_num)
    have hD : (1:ℝ) ≤ p.depth+1 := by linarith [Nat.cast_nonneg (α := ℝ) p.depth]
    have h := mul_le_mul hD hT0 (by norm_num : (0:ℝ)≤3) (by positivity : (0:ℝ)≤p.depth+1)
    nlinarith
  have hsmall : 2*p.mixCost ≤ 6*p.T/p.φ := by
    unfold Params.mixCost
    apply (le_div_iff₀ hφ).2
    have hdiv : (2 * (p.T:ℝ)/p.φ)*p.φ = 2*p.T := div_mul_cancel₀ _ hφ.ne'
    have heq : (2*(2+(1+24*p.φ)*(2*p.T/p.φ)))*p.φ =
        4*p.φ + 4*p.T + 96*p.φ*p.T := by
      calc
        _ = 4*p.φ + 2*(1+24*p.φ)*((2*p.T/p.φ)*p.φ) := by ring
        _ = _ := by rw [hdiv]; ring
    rw [heq]
    have hpT := mul_le_mul_of_nonneg_right hφ' (by positivity : (0:ℝ)≤p.T)
    nlinarith
  have hT : (p.T:ℝ) ≤ roundBound B r := by exact_mod_cast p.T_le_roundBound B r hn hm hW hδ
  refine hsmall.trans ?_
  unfold mixCostBound
  push_cast
  rw [div_eq_mul_inv,← one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num))
    (p.invPhi_le B r hn hm hW hδ) (by positivity) (by positivity)

-- Sketch: Enlarge the exact depth to its positive envelope. The
-- large integer coefficient covers the separate constant-one case.
set_option maxRecDepth 4096 in
theorem Params.twice_alpha_le_bound (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ)+1) (hδ : p.δ = 1/((B:ℝ)+1)^r) :
    2*p.α ≤ (alphaBound B r : ℝ) := by
  have hD : (p.depth:ℝ) ≤ depthBound B r := by exact_mod_cast p.depth_le_depthBound B r hn hm hW hδ
  have hT := roundBound_ge B r
  have hlog : 1≤logCount B := logCount_pos B
  have hDb : 1 ≤ depthBound B r := by
    unfold depthBound
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hmix : 2 ≤ mixCostBound B r := by
    unfold mixCostBound invPhiBound
    calc
      2 ≤ 6*3*(208*1*3) := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hT)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hT)
  have htwo : (2:ℝ) ≤ (alphaBound B r:ℝ) := by
    exact_mod_cast (show 2≤alphaBound B r from calc
      2 = 1*2 := by decide
      _ ≤ depthBound B r*mixCostBound B r := Nat.mul_le_mul hDb hmix
      _ ≤ _ := le_max_right ..)
  unfold Params.α
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  apply max_le
  · simpa using htwo
  · calc
      _ = (p.depth:ℝ)*(2*p.mixCost) := by ring
      _ ≤ (depthBound B r:ℝ)*(mixCostBound B r:ℝ) :=
        mul_le_mul hD (p.twice_mixCost_le B r hn hm hW hδ) (mul_nonneg (by norm_num) p.mixCost_pos.le) (Nat.cast_nonneg _)
      _ ≤ _ := by unfold alphaBound; push_cast; exact le_max_right ..

end BlockFlow.Approx.Level
