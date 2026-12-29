import BlockFlow.Ipm.Driver.GridPriceBudget
import BlockFlow.Rbcd.Scalar.GridLyap
import BlockFlow.Rbcd.Scalar.GridPrice

/-! One-step numerical price error on the decoded current state. The
primal block response is already fixed. Off-support coordinates are
unchanged by the sparse correction, and only supported entries need a
finite correction call. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd
open BlockFlow.Rbcd.ScalarData BlockFlow.Impl Finset
open Engine.FixedGrid Engine.FixedGrid.Price

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Rounded block rate, grid coefficients and decoded old/new primal
coordinates supply the local correction premise. The rate lower bound
follows from the original singleton rate formula and the error cap. -/
theorem gridCorrection_input (hd : d.Rep S) {R : ℝ} {k Sg : Nat} (hR : 2 ≤ R)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (i : Fin S.q) (r' : Fin S.N → ℝ) (j : Fin S.p)
    {vg mg rg r'g rate : Parts} (hS : blockGridMin R k ≤ Sg)
    (hv : value Sg vg = v j) (hm : |value Sg mg - S.M (d.coord i) j| ≤ blockGridError R k)
    (hr : value Sg rg = r (d.coord i)) (hr' : value Sg r'g = r' (d.coord i))
    (hRate : |value Sg rate - S.blockRate r v i| ≤ scalarGridError R k)
    (hM : |S.M (d.coord i) j| ≤ blockMagnitude R k ∧ |r (d.coord i)| ≤ blockMagnitude R k ∧
      |r' (d.coord i)| ≤ blockMagnitude R k) :
    (correctionParams S d r v i r' j).Approx
      (Sg,blockPriceCap R k,vg,mg,rg,r'g,rate) (scalarGridError R k) (blockMagnitude R k) := by
  have b := priceGrid_bounds hR k
  have hq : blockGridError R k ≤ scalarGridError R k :=
    (blockGrid_budget hR k).2.2.1.trans b.2.2.1
  have hRate0 : 200 ≤ S.blockRate r v i := by
    rw [← rhsParams_rate hd]
    unfold rhsParams PriceParams.rate
    dsimp
    have hsum : 0 ≤ ∑ j, |S.M (d.coord i) j| * (1 + |v j|) := sum_nonneg fun j _ => by positivity
    linarith [abs_nonneg (r (d.coord i)),abs_nonneg (S.F 0 (d.coord i))]
  refine ⟨(BlockFlow.Ipm.GridTrim.gridAt_pos R _).trans_le hS,
    (blockGridError_of_scale hR hS).trans hq,?_,hm.trans hq,?_,?_,hRate,hRate0,?_,hM.1,hM.2.1,hM.2.2⟩
  · dsimp [correctionParams]; rw [hv,sub_self,abs_zero]; exact b.1
  · dsimp [correctionParams]; rw [hr,sub_self,abs_zero]; exact b.1
  · dsimp [correctionParams]; rw [hr',sub_self,abs_zero]; exact b.1
  · dsimp
    linarith [(abs_le.mp hRate).1,b.2.1]

/-- A selected finite block correction obeys the common price error. -/
theorem gridCorrection_error (hd : d.Rep S) {R : ℝ} {k : Nat} (hR : 2 ≤ R)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (i : Fin S.q) (r' : Fin S.N → ℝ) (j : Fin S.p)
    (hoff : ∀ c, S.blk c ≠ i → r' c = r c) {x : CorrectionInput}
    (h : (correctionParams S d r v i r' j).Approx x (scalarGridError R k) (blockMagnitude R k))
    (hbound : |(S.blockStep r v i r').2 j| ≤ blockMagnitude R k)
    (hcap : blockPriceCap R k ≤ x.2.1) :
    |value x.1 (correctPrice x) - (S.blockStep r v i r').2 j| ≤ priceGridError R k := by
  rw [← correctionParams_eq hd i hoff j] at hbound ⊢
  exact CorrectionParams.correct_price_error_le h (blockMagnitude_ge hR k)
    (priceGrid_bounds hR k).2.1 (priceGrid_bounds hR k).2.2.2.1 hbound
    ((blockPriceCap_enough hR k).trans (by exact_mod_cast hcap))

/-- Cached prediction is the price-step branch. Its tighter nested
prediction tolerance fits the same post-step price envelope. -/
theorem gridPrediction_error {R : ℝ} {k : Nat} (hR : 2 ≤ R)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (j : Fin S.p) {x : CachedInput}
    (h : (predictParams S r v j).Approx (cachedPrepare x) (blockGridError R k)
      (3 * (blockMagnitude R k) ^ 2 * blockGridError R k)
      (4 * (blockMagnitude R k) ^ 2 * blockGridError R k)
      (blockMagnitude R k) ((blockMagnitude R k) ^ 3))
    (hb : |S.predict r v j| ≤ blockMagnitude R k) (hc : blockPriceCap R k ≤ x.1) :
    |value x.2.1.1 (cachedPredict x) - S.predict r v j| ≤ priceGridError R k := by
  let M := blockMagnitude R k
  let q := blockGridError R k
  let E := PriceParams.exponentError q (3*M^2*q) (4*M^2*q) M (M^3)
  have hM := blockMagnitude_ge hR k
  have hM0 : 0 ≤ M := by linarith
  have hq := h.q_nonneg
  have hBudget := blockGrid_budget hR k
  have hE : E ≤ 4096 * M ^ 5 * q := (PriceParams.error_le_power hM hq hBudget.2.2.2.1
    le_rfl le_rfl (by positivity) le_rfl).1
  have hbound : 2 * (1 + |S.predict r v j|) ≤ (x.1 : ℝ) :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by norm_num)).trans
      ((blockPriceCap_enough hR k).trans (by exact_mod_cast hc))
  have hp := cached_predict_approx j h (hE.trans hBudget.2.2.2.2) hbound
  have hpred : 2 * (1 + |S.predict r v j|) * E ≤ predictedError R k := calc
    _ ≤ 4 * M * (4096 * M ^ 5 * q) :=
      mul_le_mul (by linarith) hE (by
        unfold E PriceParams.exponentError PriceParams.numError PriceParams.rateError; positivity)
        (by positivity)
    _ = _ := by unfold predictedError; change _ = 16384 * M ^ 6 * q; ring
  have b := priceGrid_bounds hR k
  have hqle : scalarGridError R k ≤ priceGridError R k := by
    change scalarGridError R k ≤ 64 * M ^ 3 * scalarGridError R k
    have hpow : 1 ≤ M ^ 3 := one_le_pow₀ hM
    nlinarith [mul_le_mul_of_nonneg_right hpow b.1]
  exact hp.trans (hpred.trans (b.2.2.1.trans hqle))

/-- Any price vector obtained by these coordinatewise finite updates
causes at most the public local price-potential error. No price updates
are required outside their sparse support. -/
theorem gridPrice_lyap {R : ℝ} {k : Nat} (hR : 2 ≤ R)
    {rs r' : Fin S.N → ℝ} {vs v' w : Fin S.p → ℝ}
    (hp : (S.p : ℝ) ≤ blockMagnitude R k)
    (hs : ∀ j, |vs j| ≤ blockMagnitude R k) (hv : ∀ j, |v' j| ≤ blockMagnitude R k)
    (hw : ∀ j, |w j - v' j| ≤ priceGridError R k) :
    |S.lyap rs vs r' w - S.lyap rs vs r' v'| ≤ priceLyapError R k := by
  let M := blockMagnitude R k
  let e := priceGridError R k
  have hM := blockMagnitude_ge hR k
  have hM0 : 0 ≤ M := by linarith
  have hBudget := priceGrid_bounds hR k
  have hsum : ∑ j, |w j - v' j| ≤ M * e := by
    calc
      _ ≤ ∑ _ : Fin S.p, e := sum_le_sum fun j _ => hw j
      _ = (S.p : ℝ) * e := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hBudget.2.2.2.2.1
  have hw' : ∀ j, |w j| ≤ 2*M := fun j => by
    linarith [abs_sub_abs_le_abs_sub (w j) (v' j),hw j,hv j,hBudget.2.2.2.2.2]
  have ht := S.lyap_price_perturb (rs := rs) (r := r') (Y := 2*M)
    (fun j => (hs j).trans (by linarith)) (fun j => (hv j).trans (by linarith)) hw'
  exact ht.trans (calc
    _ ≤ 4 * (2*M) * (M*e) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by unfold e priceGridError priceLyapError M; ring)

end BlockFlow.Ipm.Driver
