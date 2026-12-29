import BlockFlow.Ipm.Nonlinear.Refine.CallPlan
import BlockFlow.Rbcd.BlockSolver.Regularity

/-!
# Progress at a restricted exact block response

Paper §5.2. The trial cutoff, response norm estimate and rate bound
control the gradient pairing of a response with the original point.
Only the selected block is retained in the move, so no estimate of
the gradients of unrelated blocks is needed.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Rbcd.BlockSolver
open SaddleSystem Finset

-- Sketch: The restricted response keeps its interior coordinates
-- on the block and uses the interior zero vector outside it.
theorem restrict_domain {S : SaddleSystem} {i : Fin S.q} {w : Fin S.N → ℝ}
    (hw : S.Dom w) : S.Dom (BlockSolver.restrict S i w) := by
  intro j
  unfold BlockSolver.restrict
  split_ifs
  · exact hw j
  · exact S.lo_neg j

-- Sketch: Increase both partial norms in the total-rate estimate to the
-- stopping cutoff and use the initial rate budget with mass s*k.
theorem block_rate_bound {S : SaddleSystem} {rs vs} {U s k : ℝ}
    (hu : Initial S rs vs U) (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k) (hk0 : 0 ≤ k)
    {r v} (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) (i : Fin S.q) :
    S.blockRate r v i ≤ rate U (s*k) := by
  have hr : ∑ c, |r c| ≤ cutoff U :=
    (le_add_of_nonneg_right (by positivity)).trans hreg.le
  have hv : ∑ j, |v j| ≤ cutoff U :=
    (le_add_of_nonneg_left (by positivity)).trans hreg.le
  have hrate := hu.rate_bound (mul_nonneg hs0 hk0)
  simp only [mul_one] at hrate
  calc
    _ ≤ ∑ k, S.blockRate r v k :=
      single_le_sum (f := S.blockRate r v) (fun k _ => blockRate_nonneg_gen S r v k) (mem_univ i)
    _ ≤ S.totalRate r v := le_add_of_nonneg_left (sum_nonneg fun j _ => priceRate_nonneg_gen S r v j)
    _ ≤ _ := (S.totalRate_le hs hs0 hk r v).trans (le_trans (by gcongr) hrate)

-- Sketch: The response lemma bounds its one-norm on the selected block.
-- The original state's block dimension and norm are both covered by U+Bcut.
theorem restrict_norm {S : SaddleSystem} {rs vs} {U : ℝ}
    (hu : Initial S rs vs U) {r v} {i : Fin S.q} {w : Fin S.N → ℝ}
    (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hw : S.IsBlockResponse r v i w) :
    ∑ c, |BlockSolver.restrict S i w c| ≤ responseBound U := by
  have hcard : S.blockDim i ≤ S.N := by unfold blockDim; exact (card_filter_le _ _).trans_eq (by simp)
  have hdim : (S.blockDim i : ℝ) ≤ U := by
    have hc : (S.blockDim i : ℝ) ≤ S.N := by exact_mod_cast hcard
    linarith [hu.dim, Nat.cast_nonneg (α := ℝ) S.p]
  have hn : (∑ c with S.blk c = i, |r c|) ≤ cutoff U :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans
      ((le_add_of_nonneg_right (by positivity)).trans hreg.le)
  have hb : S.bCoef r i ≤ U + cutoff U := by
    unfold bCoef
    exact add_le_add hdim hn
  have h0 : 0 ≤ U + cutoff U := by unfold cutoff; linarith [hu.one_le]
  have he : ∑ c, |BlockSolver.restrict S i w c| = ∑ c with S.blk c = i, |w c| := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : S.blk j = i <;> simp [BlockSolver.restrict, h]
  rw [he]
  unfold responseBound
  linarith [(S.response_small hr hw).1, hb, h0]

/-- Pairing budget for a restricted response. The rate and row-mass
factors are explicit, and the magnitude cap is common to every block. -/
def localPairBound (U s k : ℝ) : ℝ :=
  (2 * rate U (s*k) + s + 2) * responseBound U ^ 2

-- Sketch: The exact block equation bounds F on the block using the
-- rate, the predicted prices and the response norm. Outside the block
-- the pairing vanishes. The block locality of F permits zero padding.
theorem response_pairing_bound {S : SaddleSystem} {rs vs} {U s k : ℝ}
    (hu : Initial S rs vs U) (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k) (hk0 : 0 ≤ k)
    {r v} {i : Fin S.q} {w : Fin S.N → ℝ}
    (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hw : S.IsBlockResponse r v i w) :
    ∑ c, (S.F (BlockSolver.restrict S i w) c - S.F 0 c) * BlockSolver.restrict S i w c ≤ localPairBound U s k := by
  let M := responseBound U
  let R := rate U (s*k)
  have hU : 0 ≤ U := by linarith [hu.one_le]
  have hM : 0 ≤ M := responseBound_nonneg hU
  have hR : 0 ≤ R := zero_le_one.trans (rate_ge_one hu.one_le (mul_nonneg hs0 hk0))
  have hsum := restrict_norm hu hr hreg hw
  have hcoord (c : Fin S.N) : |BlockSolver.restrict S i w c| ≤ M :=
    (single_le_sum (f := fun c => |BlockSolver.restrict S i w c|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans hsum
  have hrnorm : (∑ c, |r c|) ≤ cutoff U :=
    (le_add_of_nonneg_right (by positivity)).trans hreg.le
  have hvnorm : (∑ j, |v j|) ≤ cutoff U :=
    (le_add_of_nonneg_left (by positivity)).trans hreg.le
  have hrc (c : Fin S.N) : |r c| ≤ M := by
    have h := (single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans hrnorm
    unfold M responseBound cutoff at *
    linarith
  have hpred (j : Fin S.p) : |S.predict r v j| ≤ M := by
    have h := (single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans hvnorm
    have hp := (S.predict_close r v j).2
    unfold aCoef at hp
    unfold M responseBound cutoff at *
    linarith [hu.one_le]
  have hMv (c : Fin S.N) : |S.Mv (S.predict r v) c| ≤ s * M := calc
    _ ≤ ∑ j, |S.M c j * S.predict r v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |S.M c j| * M := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hpred j) (abs_nonneg _)
    _ = (∑ j, |S.M c j|) * M := by rw [sum_mul]
    _ ≤ s * M := mul_le_mul_of_nonneg_right (hs c) hM
  have hF0 (c : Fin S.N) : |S.F 0 c| ≤ M := by
    have h := (single_le_sum (f := fun c => |S.F 0 c|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans hu.primal
    unfold M responseBound cutoff
    linarith
  have hterm (c : Fin S.N) (hc : S.blk c = i) :
      |S.F (BlockSolver.restrict S i w) c - S.F 0 c| ≤ (2 * R + s + 2) * M := by
    have hwc : |w c| ≤ M := by simpa [BlockSolver.restrict, hc] using hcoord c
    have hH1 := (abs_H_le_abs (r c)).trans (hrc c)
    have hH2 := (abs_H_le_abs (w c)).trans hwc
    have hRate := block_rate_bound hu hs hs0 hk hk0 hreg i
    have hRate0 := blockRate_nonneg_gen S r v i
    have hRatePos : 0 < S.blockRate r v i := by
      have hcard : (0 : ℝ) < ((univ.filter fun c => S.blk c = i).card : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
      unfold blockRate bCoef
      have h1 : 0 ≤ ∑ c with S.blk c = i, |r c| := sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| := sum_nonneg fun _ _ => abs_nonneg _
      have h3 : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
        sum_nonneg fun j _ => mul_nonneg (mBlock_nonneg_gen S i j) (aCoef_nonneg_gen S v j)
      linarith
    have hf : S.F (BlockSolver.restrict S i w) c = S.F w c :=
      S.F_local _ _ c fun j hj => by simp [BlockSolver.restrict, hj.trans hc]
    have he := hw.2.2 c hc
    field_simp [hRatePos.ne'] at he
    have heq : S.F w c - S.F 0 c =
        S.blockRate r v i * (H (r c) - H (w c)) + S.Mv (S.predict r v) c -
          S.mu * H (r c) - S.F 0 c := by linarith
    rw [hf, heq]
    have h1 : |S.blockRate r v i * (H (r c) - H (w c))| ≤ R * (2 * M) := by
      rw [abs_mul, abs_of_nonneg hRate0]
      exact mul_le_mul hRate ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hR
    have h2 : |S.mu * H (r c)| ≤ M := by
      rw [abs_mul, abs_of_pos S.mu_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) S.mu_le_one).trans hH1
    have ha := abs_sub (S.blockRate r v i * (H (r c) - H (w c)) +
      S.Mv (S.predict r v) c - S.mu * H (r c)) (S.F 0 c)
    have hb := abs_sub (S.blockRate r v i * (H (r c) - H (w c)) +
      S.Mv (S.predict r v) c) (S.mu * H (r c))
    have hd := abs_add_le (S.blockRate r v i * (H (r c) - H (w c))) (S.Mv (S.predict r v) c)
    linarith only [ha, hb, hd, h1, h2, hMv c, hF0 c]
  calc
    _ ≤ ∑ c, (2 * R + s + 2) * M * |BlockSolver.restrict S i w c| := by
      apply sum_le_sum
      intro c _
      by_cases hc : S.blk c = i
      · apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hterm c hc) (abs_nonneg _)
      · simp [BlockSolver.restrict, hc]
    _ = (2 * R + s + 2) * M * ∑ c, |BlockSolver.restrict S i w c| := by rw [mul_sum]
    _ ≤ localPairBound U s k := by
      unfold localPairBound
      change _ ≤ (2 * R + s + 2) * M^2
      nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ (2 * R + s + 2) * M by positivity)]

end BlockFlow.Ipm.Nonlinear.Refine
