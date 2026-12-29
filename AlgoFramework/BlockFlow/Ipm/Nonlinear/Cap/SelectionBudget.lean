import BlockFlow.Ipm.Nonlinear.Cap.Selection

/-!
# The selected trial alphabet pays for the top-level rounding error

The numerical trial budget is already strong enough for D≥k when
there is a block option. Indeed its batch length is at least k, and
the sampling allowance requires an alphabet larger than that length.
-/

namespace BlockFlow.Ipm.Nonlinear.Cap

open BlockFlow.Rbcd SaddleSystem BlockFlow.Rbcd.Budget BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear.Refine

-- Sketch: The number of halving batches is positive because U≥1
-- and the selected gap is at most one. The first batch alone costs k.
theorem width_le_steps {S : SaddleSystem} {rs vs} {U s k ζ : ℝ}
    (hu : Initial S rs vs U) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    k ≤ (steps U (s*k) S.mu ζ : ℝ) := by
  have hU : 0 ≤ U := by linarith [hu.one_le]
  have hs0 : 0 ≤ s := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hRate : k ≤ rate U (s*k) := by
    unfold rate
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hk0 hU),
      mul_nonneg hk0 (sub_nonneg.mpr hu.one_le), hU, hk0]
  have hRate0 : 0 ≤ rate U (s*k) := hk0.trans hRate
  have hdiv : rate U (s*k) ≤ rate U (s*k)/S.mu := by
    rw [le_div_iff₀ S.mu_pos]
    exact mul_le_of_le_one_right hRate0 S.mu_le_one
  have hceil : k ≤ (⌈rate U (s*k)/S.mu⌉₊ : ℝ) := hRate.trans (hdiv.trans (Nat.le_ceil _))
  have hratio : 2 ≤ U/(ζ/32) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hu.one_le]
  have hhalf : 1 ≤ halvingsFor U (ζ/32) := scaleBits_pos hratio
  have hstep : ⌈rate U (s*k)/S.mu⌉₊ ≤ steps U (s*k) S.mu ζ := by
    unfold steps
    exact (by simp : ⌈rate U (s*k)/S.mu⌉₊ = ⌈rate U (s*k)/S.mu⌉₊*1).le.trans
      (Nat.mul_le_mul_left _ hhalf)
  exact hceil.trans (by exact_mod_cast hstep)

-- Sketch: The sampling numerator is at least one if a block option
-- exists. Divide its bound by the allowance, which is at most 1/(K+1).
theorem alphabet_ge_width {S : SaddleSystem} {rs vs} {U s k Y radius LF η ζ err : ℝ}
    {Lc D K : ℕ} [NeZero D] (hu : Initial S rs vs U)
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hq : 0 < S.q)
    (b : TrialBudget S U s k Y radius LF η ζ err Lc D K) :
    k ≤ (D : ℝ) := by
  have hζ1 : ζ ≤ 1 := b.gap_le.trans (min_le_left _ _)
  have hK := (width_le_steps hu hs hk b.gap hζ1).trans
    (show (steps U (s*k) S.mu ζ : ℝ) ≤ K by exact_mod_cast b.length)
  have hq' : (1 : ℝ) ≤ S.q := by exact_mod_cast hq
  have hd : (1 : ℝ) ≤ S.p+S.q := by linarith [Nat.cast_nonneg (α := ℝ) S.p]
  have hU1 : 1 ≤ (2048*U)^2 := by
    have h : 1 ≤ 2048*U := by linarith [hu.one_le]
    nlinarith
  have hn : 1 ≤ numerator U S.p S.q Lc := by
    unfold numerator
    have hc : (1 : ℝ) ≤ 4*((Lc : ℝ)+2)*(S.p+S.q) := by
      have hl : (1 : ℝ) ≤ 4*((Lc : ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) Lc]
      calc
        1 = 1*1 := by norm_num
        _ ≤ _ := mul_le_mul hl hd (by norm_num) (by linarith)
    calc
      1 = 1*1 := by norm_num
      _ ≤ _ := mul_le_mul hc hU1 (by norm_num) (by linarith)
  have hD := (b.sample : numerator U S.p S.q Lc / D ≤ allowance ζ K)
  have hD' : 0 < (D : ℝ) := by exact_mod_cast NeZero.pos D
  rw [div_le_iff₀ hD'] at hD
  have h := hn.trans hD
  unfold allowance at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  have hζD := mul_le_mul_of_nonneg_right hζ1 hD'.le
  linarith only [h, hζD, hK, Nat.cast_nonneg (α := ℝ) K]

-- Sketch: In the absence of block options the event is empty.
-- Otherwise the selected numerical budget controls the alphabet size.
theorem block_count_budget {S : SaddleSystem} {rs vs} {U s k Y radius LF η ζ err : ℝ}
    {Lc D K : ℕ} [NeZero D] (hu : Initial S rs vs U)
    (hs : 1 ≤ s) (hk : 1 ≤ k)
    (b : TrialBudget S U s k Y radius LF η ζ err Lc D K) {r v}
    (hreg : (∑ c, |r c|)+∑ j, |v j| < cutoff U) :
    ∑ g : Fin D × Fin D,
      (if IsBlock S (S.sel2 (rate U (s*k)) D r v g) then (1 : ℝ) else 0) ≤
      2 * (Fintype.card (Fin D × Fin D) : ℝ) / k := by
  by_cases hq : 0 < S.q
  · exact block_count_cap hu hs hk (alphabet_ge_width hu hs hk hq b) hreg
  · have hq0 : S.q=0 := by omega
    have hz : ∀ o : Option (Fin (S.p+S.q)), ¬ IsBlock S o := by
      intro o
      cases o with
      | none => simp [IsBlock]
      | some i =>
        have hi := i.isLt
        simp only [IsBlock]
        omega
    simp only [hz, if_false, Finset.sum_const_zero]
    positivity

end BlockFlow.Ipm.Nonlinear.Cap
