import BlockFlow.Ipm.Nonlinear.Words.Runtime.Correction
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockCorrection

/-! # A sufficient grid for the actual aggregate block correction
Fund the common correction error, the finite exponent error and
the total supported price-write budget by one dyadic enlargement. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Gen Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

namespace Correction

noncomputable def tolerance (t : Trial S D K) : ℝ :=
  min 1 (min ((1/4 : ℝ)/(16*(2*priceBound t.U)^2))
    (t.priceTolerance/((t.Lc+1:ℝ)*(256*(priceBound t.U)^3))))

noncomputable def bits (t : Trial S D K) : ℕ :=
  scaleBits (coefficient t / tolerance t)

-- Sketch: the response magnitude is positive and the trial's
-- allocated price tolerance is positive. The extra one in the
-- support denominator handles empty support as well.
theorem tolerance_pos (t : Trial S D K) : 0<tolerance t := by
  have hY : 0<priceBound t.U := zero_lt_one.trans_le (lower t)
  have ht : 0<t.priceTolerance := by
    unfold Trial.priceTolerance
    have h := t.budget.gap
    have ha : 0<allowance t.ζ K := by unfold allowance; positivity
    exact lt_min zero_lt_one (div_pos ha (by positivity))
  unfold tolerance
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

-- Sketch: the chosen denominator dominates the ratio of the
-- public correction coefficient to its allowed error.
theorem error_le_tolerance (t : Trial S D K) {n : ℕ} (h : 2^bits t≤n) :
    error t n≤tolerance t := by
  have hn : 0<n := Nat.one_le_two_pow.trans h
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hle := (le_dyadicScale (coefficient t / tolerance t)).trans (by
    change (2:ℝ)^bits t≤n
    exact_mod_cast h)
  unfold error
  exact (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using (div_le_iff₀ (tolerance_pos t)).mp hle)

-- Sketch: each summand of the minimum pays one of the registered
-- correction inequalities. Increasing the price-support factor
-- by one ensures a strictly positive divisor without changing the
-- required price-write bound.
theorem funded (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) (hc : 2^bits t≤n) :
    error t n≤1 ∧
    16*(2*priceBound t.U)^2*error t n≤1/4 ∧
    (t.Lc:ℝ)*(256*(priceBound t.U)^3*error t n)≤(t.grid n hs).p := by
  have hY : 0<priceBound t.U := zero_lt_one.trans_le (lower t)
  have hδ := error_le_tolerance t hc
  have hδ0 : 0≤error t n := (by positivity : 0≤1/(n:ℝ)).trans (unit t n)
  have hsmall := hδ.trans ((min_le_right _ _).trans
    (min_le_left ((1/4:ℝ)/(16*(2*priceBound t.U)^2)) _))
  have hsum := hδ.trans ((min_le_right _ _).trans
    (min_le_right _ (t.priceTolerance/((t.Lc+1:ℝ)*(256*priceBound t.U^3)))))
  refine ⟨hδ.trans (min_le_left _ _),?_,?_⟩
  · have hp := (le_div_iff₀ (by positivity : 0<16*(2*priceBound t.U)^2)).mp hsmall
    convert hp using 1 <;> first | rfl | ring
  · have hp := (le_div_iff₀ (by positivity : 0<(t.Lc+1:ℝ)*(256*priceBound t.U^3))).mp hsum
    have he : (t.Lc+1:ℝ)*(256*priceBound t.U^3*error t n)≤t.priceTolerance := by
      convert hp using 1 <;> first | rfl | ring
    exact (mul_le_mul_of_nonneg_right (by linarith : (t.Lc:ℝ)≤t.Lc+1)
      (by positivity)).trans he

-- Sketch: the actual decoded target is the trial's approximate
-- primal response. Live-state and response magnitudes bound the
-- signed change; the old integer block rate and exact local dot
-- increments supply the funded quantitative correction hypotheses.
-- The aggregate correction theorem pays all supported price writes.
theorem price_error (t : Trial S D K) {n cap R : ℕ}
    (hs : 2^t.sampleBits≤n) (hc : 2^bits t≤n)
    (z : Mutable) (i : Fin S.q) (target : FiniteState S) (d : Fin S.p → Parts)
    (hdom : S.Dom (observe S n z).1)
    (hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hresp : (decoded n target).1=t.approx (observe S n z).1 (observe S n z).2 i)
    (hcap : 2*(1+priceBound t.U)≤(cap:ℝ))
    (hdelta : ∀ j, S.mBlock i j≠0 → raw (d j)/(n:ℝ)^2=
      gridDelta S n (observe S n z).1 (decoded n target).1 i j)
    (hrate : (R:ℝ)/(n:ℝ)^2=(t.grid n hs).mag.system.blockRate
      (observe S n z).1 (observe S n z).2 i)
    (hcorrect : ∀ j, S.mBlock i j≠0 → target.2 j=
      aggregateCorrection n cap ((readState S z).2 j) (d j) R)
    (hoff : ∀ j, S.mBlock i j=0 → (decoded n target).2 j=(observe S n z).2 j) :
    ∑ j, |(decoded n target).2 j-(S.blockStep (observe S n z).1 (observe S n z).2 i
      (t.approx (observe S n z).1 (observe S n z).2 i)).2 j|≤(t.grid n hs).p := by
  have hn : 0<n := Nat.one_le_two_pow.trans hs
  let r := (observe S n z).1
  let v := (observe S n z).2
  let w := (decoded n target).1
  have ho : ∀ c,S.blk c≠i → w c=r c := by
    change (decoded n target).1=t.approx r v i at hresp
    change ∀ c,S.blk c≠i → (decoded n target).1 c=r c
    rw [hresp]
    exact t.region.off r v hdom hlive i
  have hr : ∀ c, |r c|≤priceBound t.U := by
    intro c
    have hs : ∑ c, |r c|≤priceBound t.U := by
      change (∑ c,|r c|)+(∑ j,|v j|)<cutoff t.U at hlive
      linarith [t.region.cover,show 0≤∑ j, |v j| from sum_nonneg fun _ _=>abs_nonneg _]
    exact (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans hs
  have hw : ∀ c, |w c|≤priceBound t.U := by
    intro c
    change |(decoded n target).1 c|≤_
    rw [hresp]
    exact (t.region.bounds r v hdom hlive i c).2.1
  obtain ⟨h1,hsmall,hbudget⟩ := funded t hs hc
  exact block_price_error_of_corrections (t.grid n hs) hn z i target d hdom hlive hresp
    (unit t n) h1 hcap hsmall hbudget
    (fun j hj=>delta t hn j ho hr hw (d j) (hdelta j hj))
    (rate t hs hlive R hrate) hcorrect hoff

/-- The two shares of the price budget never exceed it when the support count
is at most both caps. -/
private theorem count_fraction {L Lc p : ℕ} (hLc : L ≤ Lc) (hLp : L ≤ p) :
    (L:ℝ)/((Lc:ℝ)+1) + (L:ℝ)/((p:ℝ)+1)^2 ≤ 1 := by
  rw [div_add_div _ _ (by positivity) (by positivity),div_le_one (by positivity)]
  have hL : (0:ℝ)≤L := Nat.cast_nonneg _
  have h1 : (L:ℝ)≤Lc := by exact_mod_cast hLc
  have h2 : (L:ℝ)≤p := by exact_mod_cast hLp
  have hp : (0:ℝ)≤p := Nat.cast_nonneg _
  rcases le_or_gt Lc p with h | h
  · have h' : (Lc:ℝ)≤p := by exact_mod_cast h
    have hm : (L:ℝ)*((Lc:ℝ)+1) ≤ (Lc:ℝ)*((p:ℝ)+1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    nlinarith only [hm, mul_le_mul_of_nonneg_right h1 (sq_nonneg ((p:ℝ)+1)), hp, hL, h']
  · have h' : (p:ℝ)+1≤Lc := by exact_mod_cast Nat.succ_le_of_lt h
    have h3 : (L:ℝ)*((p:ℝ)+1)^2 ≤ (p:ℝ)*((p:ℝ)+1)^2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h4 : ((Lc:ℝ)+1)*(L:ℝ) ≤ ((Lc:ℝ)+1)*(p:ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ)≤(p:ℝ)+1)
    nlinarith only [h3, h4, h5, hp]

/-- `price_error` at a precision whose primal magnitudes are only within `e` of
the truncated ones. The extra block-rate error is paid on the actual column
support, which has at most `min t.Lc S.p` members. -/
theorem price_error_of (t : Trial S D K) {n cap R : ℕ}
    (hs : 2^t.sampleBits≤n) (hc : 2^bits t≤n)
    {q : Precision t} (hq : GridData q n) {e : ℝ} (he : 0≤e)
    (hclose : ∀ c, abs (abs (q.mag.primal c) - abs (value n (truncateReal n (S.F 0 c)))) ≤ e)
    (hfine : 51200*(priceBound t.U)^3*(S.N:ℝ)*((S.p:ℝ)+1)^2*e ≤ t.priceTolerance)
    (z : Mutable) (i : Fin S.q) (target : FiniteState S) (d : Fin S.p → Parts)
    (hdom : S.Dom (observe S n z).1)
    (hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hresp : (decoded n target).1=t.approx (observe S n z).1 (observe S n z).2 i)
    (hcap : 2*(1+priceBound t.U)≤(cap:ℝ))
    (hdelta : ∀ j, S.mBlock i j≠0 → raw (d j)/(n:ℝ)^2=
      gridDelta S n (observe S n z).1 (decoded n target).1 i j)
    (hrate : (R:ℝ)/(n:ℝ)^2=q.mag.system.blockRate
      (observe S n z).1 (observe S n z).2 i)
    (hcorrect : ∀ j, S.mBlock i j≠0 → target.2 j=
      aggregateCorrection n cap ((readState S z).2 j) (d j) R)
    (hoff : ∀ j, S.mBlock i j=0 → (decoded n target).2 j=(observe S n z).2 j) :
    ∑ j, |(decoded n target).2 j-(S.blockStep (observe S n z).1 (observe S n z).2 i
      (t.approx (observe S n z).1 (observe S n z).2 i)).2 j|≤q.p := by
  have hn : 0<n := Nat.one_le_two_pow.trans hs
  let r := (observe S n z).1
  let v := (observe S n z).2
  let w := (decoded n target).1
  have ho : ∀ c,S.blk c≠i → w c=r c := by
    change (decoded n target).1=t.approx r v i at hresp
    change ∀ c,S.blk c≠i → (decoded n target).1 c=r c
    rw [hresp]
    exact t.region.off r v hdom hlive i
  have hr : ∀ c, |r c|≤priceBound t.U := by
    intro c
    have hs : ∑ c, |r c|≤priceBound t.U := by
      change (∑ c,|r c|)+(∑ j,|v j|)<cutoff t.U at hlive
      linarith [t.region.cover,show 0≤∑ j, |v j| from sum_nonneg fun _ _=>abs_nonneg _]
    exact (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans hs
  have hw : ∀ c, |w c|≤priceBound t.U := by
    intro c
    change |(decoded n target).1 c|≤_
    rw [hresp]
    exact (t.region.bounds r v hdom hlive i c).2.1
  obtain ⟨_,_,_⟩ := funded t hs hc
  set Y := priceBound t.U with hYdef
  have hY : 2≤Y := by
    rw [hYdef]
    unfold priceBound
    have h : 1 ≤ responseBound t.U := by
      unfold responseBound cutoff
      linarith [t.initial.one_le]
    linarith
  set P := t.priceTolerance with hPdef
  have hP1 : P≤1 := min_le_left _ _
  have hE : error t n ≤ P/(((t.Lc:ℝ)+1)*(256*Y^3)) :=
    (error_le_tolerance t hc).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE0 : 0≤error t n := (by positivity : 0≤1/(n:ℝ)).trans (unit t n)
  set x := 200*(S.N:ℝ)*e with hxdef
  have hx0 : 0≤x := by rw [hxdef]; positivity
  have hx : x*(256*Y^3)*((S.p:ℝ)+1)^2 ≤ P := by
    refine le_of_eq_of_le ?_ hfine
    rw [hxdef]
    ring
  have hY3 : (8:ℝ)≤Y^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hY 3
    norm_num at h
    exact h
  have hpos : (0:ℝ)<256*Y^3 := by positivity
  have hp0 : (0:ℝ)≤S.p := Nat.cast_nonneg _
  have hLc0 : (0:ℝ)≤t.Lc := Nat.cast_nonneg _
  have hone : (1:ℝ)≤((S.p:ℝ)+1)^2 := one_le_pow₀ (by linarith)
  have hxP : x*(256*Y^3)≤P :=
    (le_mul_of_one_le_right (by positivity) hone).trans hx
  have hEP : error t n*(256*Y^3)≤P := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<((t.Lc:ℝ)+1)*(256*Y^3))).mp hE
    refine le_trans ?_ h
    have hm : error t n*(256*Y^3)*1 ≤ error t n*(256*Y^3)*((t.Lc:ℝ)+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  set δ := error t n + x with hδdef
  have hδ0 : 0≤δ := by positivity
  have hδY : δ*(256*Y^3)≤2 := by
    rw [hδdef,add_mul]
    linarith
  have hsmall : 16*(2*Y)^2*δ≤1/4 := by
    have h1 : 16*(2*Y)^2*δ*(4*Y) = δ*(256*Y^3) := by ring
    have h2 : (2:ℝ) ≤ 1/4*(4*Y) := by linarith
    exact le_of_mul_le_mul_right (h1 ▸ hδY.trans h2) (by positivity)
  have hδ1 : δ≤1 := by
    have h : δ*1 ≤ δ*(16*(2*Y)^2) := mul_le_mul_of_nonneg_left (by nlinarith) hδ0
    nlinarith
  let L := min t.Lc S.p
  have hL : (univ.filter fun j => S.mBlock i j≠0).card ≤ L :=
    le_min (t.support i) ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have hbudget : (L:ℝ)*(256*Y^3*δ)≤q.p := by
    rw [hq.tolerance, ← hPdef]
    have hLc : (L:ℝ)≤t.Lc := by exact_mod_cast min_le_left t.Lc S.p
    have hLp : (L:ℝ)≤S.p := by exact_mod_cast min_le_right t.Lc S.p
    have hL0 : (0:ℝ)≤L := Nat.cast_nonneg _
    have hP0 : 0≤P := (by positivity : (0:ℝ)≤x*(256*Y^3)).trans hxP
    have hfrac : (L:ℝ)/((t.Lc:ℝ)+1) + (L:ℝ)/((S.p:ℝ)+1)^2 ≤ 1 :=
      count_fraction (min_le_left _ _) (min_le_right _ _)
    have h1 : error t n*(256*Y^3) ≤ P/((t.Lc:ℝ)+1) := by
      have h := (le_div_iff₀ (by positivity : (0:ℝ)<((t.Lc:ℝ)+1)*(256*Y^3))).mp hE
      rw [le_div_iff₀ (by positivity)]
      linarith only [h]
    have h2 : x*(256*Y^3) ≤ P/((S.p:ℝ)+1)^2 := by
      rw [le_div_iff₀ (by positivity)]
      exact hx
    calc
      (L:ℝ)*(256*Y^3*δ) = L*(error t n*(256*Y^3) + x*(256*Y^3)) := by rw [hδdef]; ring
      _ ≤ L*(P/((t.Lc:ℝ)+1) + P/((S.p:ℝ)+1)^2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL0
      _ = P*((L:ℝ)/((t.Lc:ℝ)+1) + (L:ℝ)/((S.p:ℝ)+1)^2) := by ring
      _ ≤ P := mul_le_of_le_one_right hP0 hfrac
  have hRate : |value n (downGrid n (R,0))-S.blockRate r v i| ≤ δ := by
    have h1 := downGrid_error hn (R,0)
    have hv : Residual.squaredValue n (R,0) = q.mag.system.blockRate r v i := by
      simpa [Residual.squaredValue,value,raw,pow_two] using hrate
    rw [hv] at h1
    have h2 := live_rates (t.grid n hs) (r:=r) (v:=v) hlive i
    change _ ≤ 1024*t.magnitude^4*(1/(n:ℝ)) at h2
    have h3 : |q.mag.system.blockRate r v i-(t.grid n hs).mag.system.blockRate r v i| ≤ x := by
      have hm : ∀ j : Fin S.p,
          q.mag.system.mBlock i j = (t.grid n hs).mag.system.mBlock i j := by
        intro j
        unfold mBlock
        change (∑ c with S.blk c=i, |q.mag.matrix c j|) = ∑ c with S.blk c=i,
          |(|value n (truncateReal n (S.M c j))|)|
        rw [hq.matrix]
      have hb : q.mag.system.bCoef r i = (t.grid n hs).mag.system.bCoef r i := rfl
      have hd : q.mag.system.blockRate r v i-(t.grid n hs).mag.system.blockRate r v i =
          200*∑ c with S.blk c=i,
            ((|q.mag.primal c|)-|(|value n (truncateReal n (S.F 0 c))|)|) := by
        have e1 : (∑ c with q.mag.system.blk c=i, |q.mag.system.F r c|) =
            ∑ c with S.blk c=i, |q.mag.primal c| := rfl
        have e1' : (∑ c with q.mag.system.blk c=i, |q.mag.system.F 0 c|) =
            ∑ c with S.blk c=i, |q.mag.primal c| := rfl
        have e2 : (∑ c with (t.grid n hs).mag.system.blk c=i, |(t.grid n hs).mag.system.F 0 c|) =
            ∑ c with S.blk c=i, |(|value n (truncateReal n (S.F 0 c))|)| := rfl
        have e3 : (∑ j, q.mag.system.mBlock i j * q.mag.system.aCoef v j) =
            ∑ j, (t.grid n hs).mag.system.mBlock i j * (t.grid n hs).mag.system.aCoef v j :=
          sum_congr rfl fun j _ => by rw [hm j]; rfl
        unfold blockRate
        rw [e1',e2,e3,hb,sum_sub_distrib]
        ring
      rw [hd,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤200),hxdef,mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      refine (sum_le_sum (g:=fun _ => e) fun c _ => by rw [abs_abs]; exact hclose c).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)) he
    have hEr : 1/(n:ℝ)+1024*t.magnitude^4*(1/(n:ℝ)) ≤ error t n := by
      unfold error coefficient
      rw [add_div,add_div]
      have hp := lower t
      have h : 0 ≤ 2*priceBound t.U*S.N/(n:ℝ) := by positivity
      rw [mul_one_div]
      exact le_add_of_nonneg_right h
    have h4 := abs_sub_le (value n (downGrid n (R,0))) (q.mag.system.blockRate r v i)
      (S.blockRate r v i)
    have h5 := abs_sub_le (q.mag.system.blockRate r v i) ((t.grid n hs).mag.system.blockRate r v i)
      (S.blockRate r v i)
    rw [hδdef]
    linarith
  exact block_price_error_of_count q hn z i target d hdom hlive hresp
    ((unit t n).trans (le_add_of_nonneg_right hx0)) hδ1 hcap hsmall hL hbudget
    (fun j hj=>(delta t hn j ho hr hw (d j) (hdelta j hj)).trans (le_add_of_nonneg_right hx0))
    hRate hcorrect hoff

end Correction
end BlockFlow.Ipm.Nonlinear.Words.Runtime
