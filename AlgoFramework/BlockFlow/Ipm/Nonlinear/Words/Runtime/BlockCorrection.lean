import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualProvider
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockCache
import BlockFlow.Gen.BregGrid.CorrectionPrecision

/-! # Arbitrary-vector block price correction
Reduce the signed change of a whole block to one squared-grid
numerator per affected price. Convert that numerator and the block
rate back to the common grid and reuse the existing finite price
correction with multiplier 1 and old increment 0. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Gen.BregGrid
open Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- Actual finite correction consumes the aggregate signed numerator
and old block-rate numerator, both in squared-grid units. -/
def aggregateCorrectionInput (n cap : ℕ) (v d : Parts) (R : ℕ) : CorrectionInput :=
  (n,cap,v,(n,0),(0,0),downGrid n d,downGrid n (R,0))

def aggregateCorrection (n cap : ℕ) (v d : Parts) (R : ℕ) : Parts :=
  correctPrice (aggregateCorrectionInput n cap v d R)

/-- The original real block correction can use one virtual unit
coefficient multiplying its aggregated signed change. -/
noncomputable def aggregateParams (S : SaddleSystem)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) (w : Fin S.N → ℝ)
    (j : Fin S.p) : CorrectionParams :=
  ⟨v j,1,0,Cache.delta S r w i j,S.blockRate r v i⟩

theorem aggregateParams_eq {r w : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} (hoff : ∀ c,S.blk c≠i → w c=r c) (j : Fin S.p) :
    (aggregateParams S r v i w j).result=(S.blockStep r v i w).2 j := by
  rw [Cache.block_price_update S hoff j]
  simp [aggregateParams,CorrectionParams.result,CorrectionParams.exponent,CorrectionParams.numerator]

-- Sketch: an affected column implies a nonempty block. Its cardinal
-- term contributes at least 200 to the block rate; all other terms
-- are nonnegative. No positive-rate premise is used on idle columns.
theorem blockRate_ge_of_support (S : SaddleSystem)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) (j : Fin S.p)
    (hj : S.mBlock i j≠0) : 200≤S.blockRate r v i := by
  have hn : (univ.filter fun c : Fin S.N => S.blk c=i).Nonempty := by
    by_contra h
    have he : (univ.filter fun c : Fin S.N => S.blk c=i)=∅ := not_nonempty_iff_eq_empty.mp h
    exact hj (by unfold mBlock; rw [he,sum_empty])
  have hcard : (1:ℝ)≤((univ.filter fun c : Fin S.N => S.blk c=i).card:ℝ) := by
    exact_mod_cast card_pos.mpr hn
  have hb : 1≤S.bCoef r i := by
    unfold bCoef
    exact hcard.trans (le_add_of_nonneg_right (sum_nonneg fun _ _=>abs_nonneg _))
  have hf : 0≤∑ c with S.blk c=i, |S.F 0 c| := sum_nonneg fun _ _=>abs_nonneg _
  have hs : 0≤∑ j,S.mBlock i j*S.aCoef v j :=
    sum_nonneg fun j _=>mul_nonneg (mBlock_nonneg_gen S i j) (aCoef_nonneg_gen S v j)
  unfold blockRate
  linarith

-- Sketch: the column has total mass at most one. If both primal
-- states are bounded by Y, their block-local aggregate is ≤2Y.
theorem delta_abs_le (S : SaddleSystem)
    {r w : Fin S.N → ℝ} {Y : ℝ} (hY : 0≤Y)
    (hr : ∀ c, |r c|≤Y) (hw : ∀ c, |w c|≤Y)
    (i : Fin S.q) (j : Fin S.p) :
    |Cache.delta S r w i j|≤2*Y := by
  unfold Cache.delta
  calc
    _ ≤ ∑ c with S.blk c=i, |S.M c j*(w c-r c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c with S.blk c=i, |S.M c j| *(2*Y) := by
      apply sum_le_sum
      intro c _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [hr c,hw c])
    _ = (∑ c with S.blk c=i, |S.M c j|)*(2*Y) := by rw [sum_mul]
    _ ≤ (∑ c, |S.M c j|)*(2*Y) :=
      mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => abs_nonneg _)) (by positivity)
    _ ≤ 1*(2*Y) := mul_le_mul_of_nonneg_right (S.col_sum j) (by positivity)
    _ = _ := one_mul _

-- Sketch: the virtual coefficient and zero old increment represent
-- their true values exactly. The earlier generic finite correction
-- proof applies with the aggregate-change and rate grid error,
-- including the exact output inverse cap.
theorem aggregateCorrection_error {r w : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} (hoff : ∀ c,S.blk c≠i → w c=r c) (j : Fin S.p)
    {n cap R : ℕ} (hn : 0<n)
    (d vg : Parts) (hv : value n vg=v j)
    {δ Y : ℝ} (hY : 1≤Y) (hδ : 1/(n:ℝ)≤δ) (hδ1 : δ≤1)
    (hchange : |value n (downGrid n d)-Cache.delta S r w i j|≤δ)
    (hrate : |value n (downGrid n (R,0))-S.blockRate r v i|≤δ)
    (hj : S.mBlock i j≠0)
    (hdb : |Cache.delta S r w i j|≤2*Y)
    (hout : |(S.blockStep r v i w).2 j|≤Y)
    (hcap : 2*(1+Y)≤(cap:ℝ))
    (hsmall : 16*(2*Y)^2*δ≤1/4) :
    |value n (aggregateCorrection n cap vg d R)-(S.blockStep r v i w).2 j|≤256*Y^3*δ := by
  let a := aggregateParams S r v i w j
  let x := aggregateCorrectionInput n cap vg d R
  have hδ0 : 0≤δ := (by positivity : 0≤1/(n:ℝ)).trans hδ
  have hR := blockRate_ge_of_support S r v i j hj
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have ha : a.Approx x δ (2*Y) := by
    constructor <;> dsimp [a,x,aggregateParams,aggregateCorrectionInput]
    exacts [hn,hδ,by rw [hv,sub_self,abs_zero]; exact hδ0,
      by simp [value,raw,hnR,hδ0],by simp [value,raw,hδ0],hchange,hrate,hR,
      by linarith [(abs_le.mp hrate).1],
      by rw [abs_one]; linarith,by rw [abs_zero]; linarith,hdb]
  have he : CorrectionParams.exponentError δ (2*Y)≤16*(2*Y)^2*δ :=
    CorrectionParams.exponentError_le (by linarith) hδ0 hδ1
  have hEq : a.result=(S.blockStep r v i w).2 j := aggregateParams_eq hoff j
  have haout : |a.result|≤Y := by rwa [hEq]
  have hc : 2*(1+|a.result|)≤(x.2.1:ℝ) :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl haout) (by norm_num)).trans hcap
  have h := CorrectionParams.correct_price_approx ha (he.trans hsmall) hc
  rw [hEq] at h
  change |value n (correctPrice x)-(S.blockStep r v i w).2 j|≤_
  calc
    _ ≤ 2*(1+|(S.blockStep r v i w).2 j|)*CorrectionParams.exponentError δ (2*Y) := h
    _ ≤ 2*(1+|(S.blockStep r v i w).2 j|)*(16*(2*Y)^2*δ) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (4*Y)*(16*(2*Y)^2*δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

-- Sketch: the actual target's primal view is the selected approximate
-- response. Its live-region magnitude and ideal output cap follow
-- from the trial. Off true support the price is unchanged exactly.
-- Sum the genuine supported corrections, whose number is at most Lc.
theorem block_price_error_of_count (q : Precision t) {n cap R : ℕ} (hn : 0<n)
    (z : Mutable) (i : Fin S.q) (target : FiniteState S) (d : Fin S.p → Parts)
    (hdom : S.Dom (observe S n z).1)
    (hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hresp : (decoded n target).1=t.approx (observe S n z).1 (observe S n z).2 i)
    {δ : ℝ} (hδ : 1/(n:ℝ)≤δ) (hδ1 : δ≤1)
    (hcap : 2*(1+priceBound t.U)≤(cap:ℝ))
    (hsmall : 16*(2*priceBound t.U)^2*δ≤1/4)
    {L : ℕ} (hL : (univ.filter fun j => S.mBlock i j≠0).card ≤ L)
    (hbudget : (L:ℝ)*(256*(priceBound t.U)^3*δ)≤q.p)
    (hchange : ∀ j, S.mBlock i j≠0 →
      |value n (downGrid n (d j))-Cache.delta S (observe S n z).1 (decoded n target).1 i j|≤δ)
    (hrate : |value n (downGrid n (R,0))-S.blockRate (observe S n z).1 (observe S n z).2 i|≤δ)
    (hcorrect : ∀ j, S.mBlock i j≠0 → target.2 j=
      aggregateCorrection n cap ((readState S z).2 j) (d j) R)
    (hoff : ∀ j, S.mBlock i j=0 → (decoded n target).2 j=(observe S n z).2 j) :
    ∑ j, |(decoded n target).2 j-(S.blockStep (observe S n z).1 (observe S n z).2 i
      (t.approx (observe S n z).1 (observe S n z).2 i)).2 j|≤q.p := by
  let r := (observe S n z).1
  let v := (observe S n z).2
  let w := (decoded n target).1
  let Y := priceBound t.U
  have hw : w=t.approx r v i := hresp
  have hδ0 : 0≤δ := (by positivity : 0≤1/(n:ℝ)).trans hδ
  have hY : 1≤Y := by
    unfold Y priceBound
    linarith [responseBound_nonneg (zero_le_one.trans t.initial.one_le)]
  have ho : ∀ c, S.blk c≠i → w c=r c := by
    rw [hw]
    exact t.region.off r v hdom hlive i
  have hr : ∀ c, |r c|≤Y := by
    intro c
    have hr' : ∑ c, |r c|≤Y := by
      change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hlive
      linarith [t.region.cover,show 0≤∑ j, |v j| from sum_nonneg fun _ _=>abs_nonneg _]
    exact (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans hr'
  have hwB : ∀ c, |w c|≤Y := by
    intro c
    rw [hw]
    exact (t.region.bounds r v hdom hlive i c).2.1
  have hprice (j : Fin S.p) : |(S.blockStep r v i w).2 j|≤Y := by
    rw [hw]
    have h := ideal_price t.initial (t.exact_response r v hdom) t.region hdom hlive (Fin.natAdd S.p i) j
    simpa only [optStep,Fin.addCases_right] using h
  have hdiff (j : Fin S.p) (hj : S.mBlock i j≠0) :
      |(decoded n target).2 j-(S.blockStep r v i w).2 j|≤256*Y^3*δ := by
    change |value n (target.2 j)-(S.blockStep r v i w).2 j|≤_
    rw [hcorrect j hj]
    exact aggregateCorrection_error ho j hn (d j) ((readState S z).2 j) rfl hY hδ hδ1
      (hchange j hj) hrate hj (delta_abs_le S (zero_le_one.trans hY) hr hwB i j)
      (hprice j) hcap hsmall
  rw [← hresp]
  change (∑ j, |(decoded n target).2 j-(S.blockStep r v i w).2 j|)≤_
  calc
    _ = ∑ j with S.mBlock i j≠0, |(decoded n target).2 j-(S.blockStep r v i w).2 j| := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j _ hj
      have hz : S.mBlock i j=0 := by simpa using hj
      rw [hoff j hz,Cache.block_price_unchanged S ho hz,sub_self,abs_zero]
    _ ≤ ∑ _j with S.mBlock i _j≠0, 256*Y^3*δ :=
      sum_le_sum fun j hj => hdiff j (mem_filter.mp hj).2
    _ ≤ (L:ℝ)*(256*Y^3*δ) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    _ ≤ _ := hbudget

theorem block_price_error_of_corrections (q : Precision t) {n cap R : ℕ} (hn : 0<n)
    (z : Mutable) (i : Fin S.q) (target : FiniteState S) (d : Fin S.p → Parts)
    (hdom : S.Dom (observe S n z).1)
    (hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hresp : (decoded n target).1=t.approx (observe S n z).1 (observe S n z).2 i)
    {δ : ℝ} (hδ : 1/(n:ℝ)≤δ) (hδ1 : δ≤1)
    (hcap : 2*(1+priceBound t.U)≤(cap:ℝ))
    (hsmall : 16*(2*priceBound t.U)^2*δ≤1/4)
    (hbudget : (t.Lc:ℝ)*(256*(priceBound t.U)^3*δ)≤q.p)
    (hchange : ∀ j, S.mBlock i j≠0 →
      |value n (downGrid n (d j))-Cache.delta S (observe S n z).1 (decoded n target).1 i j|≤δ)
    (hrate : |value n (downGrid n (R,0))-S.blockRate (observe S n z).1 (observe S n z).2 i|≤δ)
    (hcorrect : ∀ j, S.mBlock i j≠0 → target.2 j=
      aggregateCorrection n cap ((readState S z).2 j) (d j) R)
    (hoff : ∀ j, S.mBlock i j=0 → (decoded n target).2 j=(observe S n z).2 j) :
    ∑ j, |(decoded n target).2 j-(S.blockStep (observe S n z).1 (observe S n z).2 i
      (t.approx (observe S n z).1 (observe S n z).2 i)).2 j|≤q.p :=
  block_price_error_of_count q hn z i target d hdom hlive hresp hδ hδ1 hcap hsmall (t.support i)
    hbudget hchange hrate hcorrect hoff

end BlockFlow.Ipm.Nonlinear.Words.Runtime
