import BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnMass
import BlockFlow.Rbcd.Scalar.GridColumnExact
import BlockFlow.Gen.BregGrid.PricePrecision

/-! The two exact column summaries and the existing scalar arithmetic
bound suffice for a fixed-grid price update in arbitrary blocks. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget
open BlockFlow.Gen.BregGrid BlockFlow.Rbcd.ScalarData Finset

private theorem weighted_column_eq (S : SaddleSystem) (r : Fin S.N → ℝ) (j : Fin S.p) :
    (∑ i, S.mBlock i j * S.bCoef r i) =
      ∑ c, |S.M c j| * S.bCoef r (S.blk c) := by
  rw [← sum_fiberwise univ S.blk (fun c => |S.M c j| * S.bCoef r (S.blk c))]
  apply sum_congr rfl
  intro i _
  unfold mBlock
  rw [sum_mul]
  apply sum_congr rfl
  intro c hc
  rw [(mem_filter.mp hc).2]

-- Sketch: Every block coefficient is bounded by total dimension and
-- primal norm. Expand the column sum by fibers, then sum the pointwise
-- unsigned coefficient error against that block's coefficient.
theorem weighted_cache_error {S : SaddleSystem} (a : SamplingMagnitudes S)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hN : (S.N : ℝ) ≤ M) {r : Fin S.N → ℝ} (hr : ∑ c, |r c| ≤ M)
    (he : a.Accurate δ) (j : Fin S.p) :
    |(∑ i, a.system.mBlock i j * a.system.bCoef r i) -
      (∑ i, S.mBlock i j * S.bCoef r i)| ≤ 2*M^2*δ := by
  have hb (i : Fin S.q) : S.bCoef r i ≤ 2*M := by
    unfold bCoef
    have hn : ((univ.filter fun c : Fin S.N => S.blk c=i).card : ℝ) ≤ S.N := by
      exact_mod_cast (show (univ.filter fun c : Fin S.N => S.blk c=i).card ≤ S.N by
        simpa using card_le_univ (univ.filter fun c : Fin S.N => S.blk c=i))
    have hs : (∑ c with S.blk c=i, |r c|) ≤ ∑ c, |r c| :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    linarith
  rw [weighted_column_eq a.system, weighted_column_eq S]
  change |(∑ c, |a.matrix c j| *S.bCoef r (S.blk c)) -
    (∑ c, |S.M c j| *S.bCoef r (S.blk c))| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ c, |(|a.matrix c j|) *S.bCoef r (S.blk c) -
        |S.M c j| *S.bCoef r (S.blk c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin S.N, δ*(2*M) := by
      apply sum_le_sum
      intro c _
      rw [← sub_mul, abs_mul, abs_of_nonneg (bCoef_nonneg_gen S r _),
        abs_of_nonneg (a.matrix_nonneg c j), abs_of_nonpos (sub_nonpos.mpr (a.matrix_le c j))]
      refine mul_le_mul ?_ (hb _) (bCoef_nonneg_gen S r _) hδ
      simpa [neg_sub] using he.matrix c j
    _ = (S.N : ℝ)*(δ*(2*M)) := by simp
    _ ≤ M*(δ*(2*M)) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

-- Sketch: If the stored signed dot is represented exactly by rounded
-- column entries, its error is at most the entry error times the
-- current primal one-norm.
theorem signed_cache_error {S : SaddleSystem} {n : ℕ} (j : Fin S.p)
    {r : Fin S.N → ℝ} {cache : Dot.Totals} {a : Fin S.N → ℝ}
    (ha : Dot.dotValue n cache=∑ c, a c*r c)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hr : ∑ c, |r c| ≤ M)
    (he : ∀ c, |a c-S.M c j| ≤ δ) :
    |Dot.dotValue n cache-S.MT r j| ≤ M*δ := by
  rw [ha,MT,← sum_sub_distrib]
  calc
    _ ≤ ∑ c, |a c*r c-S.M c j*r c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, δ*|r c| := by
      apply sum_le_sum
      intro c _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (he c) (abs_nonneg _)
    _ = δ*(∑ c, |r c|) := by rw [mul_sum]
    _ ≤ δ*M := mul_le_mul_of_nonneg_left hr hδ
    _ = _ := mul_comm _ _

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

-- Sketch: use initial magnitudes and live norm to bound the true
-- header and dot, and the rounded sampler's exact weight to establish
-- PriceParams.Approx. The common static/grid error δ is enough on each
-- input; the signed dot budget may be certified by signed_cache_error.
theorem cachedApprox_live (q : Precision t) {n : ℕ} (hn : 0<n)
    (z : Mutable) (j : Fin S.p) (x : CachedInput) {δ : ℝ}
    (hgrid : x.2.1.1=n)
    (hlive : (∑ c, |(observe S n z).1 c|) + ∑ j, |(observe S n z).2 j| < cutoff t.U)
    (hunit : 1/(n : ℝ) ≤ δ) (he : q.e ≤ δ)
    (hbase : |value n x.2.1.2.1-(observe S n z).2 j| ≤ δ)
    (hg : |value n x.2.1.2.2.1-S.g j| ≤ δ)
    (hmu : |value n x.2.1.2.2.2-S.mu| ≤ δ)
    (hdot : |Dot.dotValue n x.2.2-S.MT (observe S n z).1 j| ≤ 3*q.M^2*δ)
    (hweight : Dot.weightValue n x.2.2 =
      ∑ i, q.mag.system.mBlock i j*q.mag.system.bCoef (observe S n z).1 i) :
    (predictParams S (observe S n z).1 (observe S n z).2 j).Approx
      (cachedPrepare x) δ (3*q.M^2*δ) (4*q.M^2*δ) q.M (q.M^3) := by
  let r := (observe S n z).1
  let v := (observe S n z).2
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ 1/(n:ℝ)).trans hunit
  have hu : t.U ≤ q.M := by
    have h := q.cover
    unfold cutoff at h
    linarith [t.initial.one_le]
  have hM : 1 ≤ q.M := t.initial.one_le.trans hu
  have hN : (S.N:ℝ) ≤ q.M := by linarith [t.initial.dim,Nat.cast_nonneg (α:=ℝ) S.p]
  have hr : (∑ c, |r c|) ≤ q.M := by
    change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hlive
    linarith [q.cover,show 0 ≤ ∑ j, |v j| from sum_nonneg fun _ _ => abs_nonneg _]
  have hv : (∑ j, |v j|) ≤ q.M := by
    linarith [q.cover,hlive,show 0 ≤ ∑ c, |(observe S n z).1 c| from sum_nonneg fun _ _ => abs_nonneg _]
  have hrB (c : Fin S.N) : |r c| ≤ q.M :=
    (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ c)).trans hr
  have hvB : |v j| ≤ q.M :=
    (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ j)).trans hv
  have hgB : |S.g j| ≤ q.M :=
    (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ j)).trans (t.initial.price.trans hu)
  have hmuB : |S.mu| ≤ q.M := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one.trans hM
  have hdB : |S.MT r j| ≤ q.M^3 :=
    (MT_abs_le (zero_le_one.trans hM) hrB j).trans (by
      simpa using pow_le_pow_right₀ hM (show 1 ≤ 3 by decide))
  have hm : q.mag.Accurate δ := ⟨fun c j => (q.accurate.matrix c j).trans he,
    fun j => (q.accurate.offset j).trans he,fun c => (q.accurate.primal c).trans he⟩
  have hw := weighted_cache_error q.mag hδ (zero_le_one.trans hM) hN hr hm j
  rw [← hweight] at hw
  have hw0 : 0 ≤ (predictParams S r v j).weight := by
    change 0 ≤ ∑ i, S.mBlock i j*S.bCoef r i
    exact sum_nonneg fun i _ => mul_nonneg (mBlock_nonneg_gen S i j) (bCoef_nonneg_gen S r i)
  constructor <;> simp only [cachedPrepare,predictParams,hgrid]
  exacts [hn,hunit,hbase,hg,hmu,hdot,hw.trans (by nlinarith [mul_nonneg (sq_nonneg q.M) hδ]),hvB,hgB,hmuB,hdB,hw0]

-- Sketch: the ideal price is a coordinate of the price-only option.
-- The existing generic polynomial bound on exponent error, together
-- with the public price cap and allocated price tolerance, gives the
-- predictor error needed by the actual integer price update.
theorem priceUpdate_valid_of_cache (q : Precision t) {n : ℕ} (hn : 0<n)
    (z : Mutable) (j : Fin S.p) (x : CachedInput) (col : ℕ) {δ : ℝ}
    (hgrid : x.2.1.1=n)
    (hdom : S.Dom (observe S n z).1)
    (hlive : (∑ c, |(observe S n z).1 c|) + ∑ j, |(observe S n z).2 j| < cutoff t.U)
    (hunit : 1/(n : ℝ) ≤ δ) (he : q.e ≤ δ) (hδ1 : δ ≤ 1)
    (hbase : |value n x.2.1.2.1-(observe S n z).2 j| ≤ δ)
    (hg : |value n x.2.1.2.2.1-S.g j| ≤ δ)
    (hmu : |value n x.2.1.2.2.2-S.mu| ≤ δ)
    (hdot : |Dot.dotValue n x.2.2-S.MT (observe S n z).1 j| ≤ 3*q.M^2*δ)
    (hcap : 2*(1+priceBound t.U) ≤ (x.1 : ℝ))
    (hbudget : 8192*(1+priceBound t.U)*q.M^5*δ ≤ q.p)
    (hgMag : |value n x.2.1.2.2.1|=|q.mag.system.g j|)
    (hweight : Dot.weightValue n x.2.2 =
      ∑ i, q.mag.system.mBlock i j*q.mag.system.bCoef (observe S n z).1 i)
    (hcol : (col:ℝ)/(n:ℝ) = q.mag.system.colTotal j) :
    PriceValid q n z j (Updates.priceUpdate (j.val,x,col)) := by
  have ha := cachedApprox_live q hn z j x hgrid hlive hunit he hbase hg hmu hdot hweight
  have hδ := ha.q_nonneg
  have hM : 1 ≤ q.M := by
    have h := q.cover
    unfold cutoff at h
    linarith [t.initial.one_le]
  have hpredBound : |S.predict (observe S n z).1 (observe S n z).2 j| ≤ priceBound t.U := by
    have hi := ideal_price t.initial (t.exact_response _ _ hdom) t.region hdom hlive
      (Fin.castAdd S.q j) j
    simpa only [optStep,Fin.addCases_left,SaddleSystem.priceStep,Function.update_self] using hi
  have hY : 2 ≤ priceBound t.U := by
    unfold Refine.priceBound
    linarith [responseBound_nonneg (zero_le_one.trans t.initial.one_le)]
  have hErr := (PriceParams.error_le_power hM hδ hδ1 (le_refl (3*q.M^2*δ))
    (le_refl (4*q.M^2*δ)) (by positivity : 0 ≤ 4*q.M^2*δ) (le_refl (q.M^3))).1
  have hE : PriceParams.exponentError δ (3*q.M^2*δ) (4*q.M^2*δ) q.M (q.M^3) ≤ 1/4 := by
    have hnon : 0 ≤ 4096*q.M^5*δ := by positivity
    have hb' : 2*(1+priceBound t.U)*(4096*q.M^5*δ) ≤ q.p := by
      convert hbudget using 1; ring
    have h4 : 4*(4096*q.M^5*δ) ≤ q.p :=
      (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ 2*(1+priceBound t.U)) hnon).trans hb'
    exact hErr.trans (by linarith [q.guard])
  have hp := cached_predict_approx (S:=S) j ha hE
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hpredBound) (by norm_num)).trans hcap)
  rw [hgrid] at hp
  apply priceUpdate_valid q hn z j x col hgrid _ hgMag hweight hcol
  calc
    _ ≤ _ := hp
    _ ≤ 2*(1+|S.predict (observe S n z).1 (observe S n z).2 j|)*(4096*q.M^5*δ) :=
      mul_le_mul_of_nonneg_left hErr (by positivity)
    _ ≤ 2*(1+priceBound t.U)*(4096*q.M^5*δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpredBound) (by norm_num)) (by positivity)
    _ = 8192*(1+priceBound t.U)*q.M^5*δ := by ring
    _ ≤ q.p := hbudget

end BlockFlow.Ipm.Nonlinear.Words.Runtime
