import BlockFlow.Ipm.Driver.GridDrift
import BlockFlow.Rbcd.Scalar.GridSampler.Encoding
import BlockFlow.Algo.AttemptBudget

/-! Original trial parameters suffice also for the local arithmetic
errors. The approximate response and rounded price providers are
contracted at the decoded current state; their implementation may
use sparse mutable storage. The cap and static magnitude rounding
are the concrete fixed-grid boundary choices. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Rbcd.Budget BlockFlow.Rbcd.SaddleSystem Finset
open Engine.Independent Engine.Stochastic Engine.FixedGrid

variable {S : SaddleSystem}

/-- The original rate cap rounded up in squared-grid units. -/
noncomputable def gridRateCap (Sg : Nat) (U s : ℝ) : ℝ :=
  (ceilReal (Sg * Sg) (rate U s) : ℝ) / ((Sg * Sg : Nat) : ℝ)

/-- One additional allowance covers both numerical sources. The
original stopped contraction has enough slack for the enlarged noise
bound while preserving the same failure probability. -/
theorem grid_noise_budget {R U s Y ζ ε : ℝ} {k K D L : Nat} {S : SaddleSystem}
    (hR : 2 ≤ R) (hζ : 0 < ζ) (hs : 0 ≤ s) (hY : 0 ≤ Y)
    (he : 1 / dyadicScale R ^ (33*k+1366) ≤ localError ζ K (lam Y s))
    (hsample : numerator U S.p S.q L / D ≤ allowance ζ K)
    (hε : ε ≤ localError ζ K (lam Y s)) :
    K * (numerator U S.p S.q L / D + lam Y s * ε +
      gridSamplerError R k + priceLyapError R k) ≤ ζ / 16 := by
  have hΛ : 0 ≤ lam Y s := by unfold lam; positivity
  have hbase := drift_le hζ hΛ hsample hε
  have hsample' := gridSamplerError_le hR hΛ he
  have hprice := priceLyapError_le hR hΛ he
  have hround : (K : ℝ) * (gridSamplerError R k + priceLyapError R k) ≤ ζ / 64 := calc
    _ ≤ K * allowance ζ K := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ (K+1 : ℝ) * allowance ζ K := mul_le_mul_of_nonneg_right (by linarith) (by unfold allowance; positivity)
    _ = _ := by unfold allowance; field_simp
  rw [show (K : ℝ) * (numerator U S.p S.q L / D + lam Y s * ε +
    gridSamplerError R k + priceLyapError R k) =
    K * (numerator U S.p S.q L / D + lam Y s * ε) +
      K * (gridSamplerError R k + priceLyapError R k) by ring]
  linarith

/-- The decoded rounded two-level process. The approximate response and
price functions give mathematical views of the selected finite calls. -/
noncomputable def gridProcess (S : SaddleSystem) (U s : ℝ) (Sg D : Nat) (hS : 0 < Sg)
    (resp' : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (rounded : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin (S.p + S.q) → Fin S.p → ℝ) :
    Process (Fin D × Fin D) ((Fin S.N → ℝ) × (Fin S.p → ℝ)) where
  stop := fun st => decide (cutoff U ≤ (∑ c, |st.1 c|) + ∑ j, |st.2 j|)
  step := fun st => gridStep S ((SamplingMagnitudes.ofGrid S Sg hS).system.sel2
    (gridRateCap Sg U s) D st.1 st.2) (resp' st.1 st.2) (rounded st.1 st.2) st.1 st.2

/-- In the actual rounded selection law and local arithmetic contract,
one trial's stop-or-gap probability is at most a quarter. -/
theorem grid_attempt_tail (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {R U s ε η ζ radius LF : ℝ} {k Sg D L K : Nat} [NeZero D] (hR : 2 ≤ R)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hgrid : blockGridMin R k ≤ Sg) (hS : 0 < Sg)
    (hM : a.priceBound (cutoff U) ≤ blockMagnitude R k) (hq : (S.q : ℝ) ≤ blockMagnitude R k)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ L)
    (hε : 1 / dyadicScale R ^ (33*k+1366) ≤ ε)
    (b : TrialBudget S U s (a.priceBound (cutoff U)) radius LF η ζ ε L D K)
    (resp resp' : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (rounded : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin (S.p + S.q) → Fin S.p → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (hresp' : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < cutoff U →
      ∀ i, S.IsApproxBlockResponse r v i (a.rootError (cutoff U) ε) (resp' r v i))
    (hb' : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < cutoff U →
      ∀ i c, |resp' r v i c| ≤ a.responseBound (cutoff U))
    (hprice : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < cutoff U →
      ∀ l j, |rounded r v l j - (S.optStep (resp' r v) r v l).2 j| ≤ priceGridError R k) :
    let P := gridProcess S U s Sg D hS resp' rounded
    ((Law.uniform (Fin D × Fin D)).probability K
      (fun xs => P.stop (P.run xs (0,0)) = true ∨
        ζ ≤ S.lyap rs vs (P.run xs (0,0)).1 (P.run xs (0,0)).2) : ℝ) ≤ 1 / 4 := by
  classical
  intro P
  let Y := a.priceBound (cutoff U)
  let ρ := numerator U S.p S.q L / D + lam Y s*ε + gridSamplerError R k + priceLyapError R k
  have hU0 : 0 ≤ U := by linarith [hu.one_le]
  have hY : 0 ≤ Y := (a.responseBound_nonneg _).trans (a.responseBound_le_priceBound _)
  have hB0 : 0 < dyadicScale R := by linarith [le_dyadicScale R]
  have he : 0 < ε := (div_pos zero_lt_one (pow_pos hB0 _)).trans_le hε
  have hzU : ζ ≤ U := b.gap_le.trans ((min_le_left _ _).trans hu.one_le)
  have hρ : 0 ≤ ρ := by
    have hM0 := zero_le_one.trans (blockMagnitude_ge hR k)
    have hq0 : 0 ≤ blockGridError R k := div_nonneg zero_le_one (pow_nonneg hB0.le _)
    have hsample0 : 0 ≤ numerator U S.p S.q L / D := by unfold numerator; positivity
    have hresp0 : 0 ≤ lam Y s * ε := by unfold lam; positivity
    have hsam0 : 0 ≤ gridSamplerError R k := mul_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg hM0 _)) hq0
    have hprice0 : 0 ≤ priceLyapError R k := mul_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg hM0 _)) (div_nonneg zero_le_one (pow_nonneg hB0.le _))
    exact add_nonneg (add_nonneg (add_nonneg hsample0 hresp0) hsam0) hprice0
  have hbudget : K * ρ ≤ ζ / 16 := grid_noise_budget (S := S) (L := L) hR b.gap hs0 hY
    (hε.trans b.error_le) b.sample b.error_le
  have hunit := blockGridError_of_scale hR hgrid
  let mag := SamplingMagnitudes.ofGrid S Sg hS
  have hmag := SamplingMagnitudes.ofGrid_accurate S hS hunit
  have hBgrid := ceilReal_bound (Nat.mul_pos hS hS) (zero_le_one.trans (rate_ge_one hu.one_le hs0))
  have hBer : gridRateCap Sg U s - rate U s ≤ blockGridError R k := hBgrid.2.le.trans
    ((div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hS) (by
      exact_mod_cast Nat.le_mul_of_pos_right Sg hS)).trans hunit)
  refine grid_trial_tail hu hs0 b.gap hzU hρ b.length hbudget P.step ?_ ?_
  · intro st hr hreg x
    exact gridStep_dom hr _ _ _ (fun i => (hresp' st.1 st.2 hr hreg i).1) x
  · intro st hr hreg
    exact grid_step_drift a hd hR hsol hu hs hs0 he hr hreg hM hq mag hmag hBgrid.1 hBer hL
      (resp st.1 st.2) (resp' st.1 st.2) (hresp st.1 st.2 hr)
      (hresp' st.1 st.2 hr hreg) (hb' st.1 st.2 hr hreg) (rounded st.1 st.2)
      (hprice st.1 st.2 hr hreg)

end BlockFlow.Ipm.Driver
