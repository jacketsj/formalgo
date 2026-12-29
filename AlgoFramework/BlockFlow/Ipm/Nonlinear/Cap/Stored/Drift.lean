import BlockFlow.Ipm.Nonlinear.Cap.Stored.Data

namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]

variable {t : Trial S D K} (q : Precision t)

-- Sketch: rounded_count supplies the count hypothesis for drift_general.
-- Use sampling_noise, TrialBudget.error_le, price_error and uniform_drift_add.
theorem Precision.drift (hr : S.Dom r)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff t.U)
    (rounded : Prices S) (hc : q.Close r v rounded) :
    (∑ x : Draw D, ((Law.uniform (Draw D)).mass x : ℝ) *
      S.lyap t.rs t.vs (q.step r v rounded x).1 (q.step r v rounded x).2) ≤
    (1 - S.mu / rate t.U (t.s*t.k)) * S.lyap t.rs t.vs r v +
      4 * allowance t.ζ K := by
  let Y := priceBound t.U
  let δ := (D+1 : ℝ)*(t.Lc+2) + (D : ℝ)^2*(1024*q.M^4*q.e+q.e)
  have hU : 0 ≤ t.U := zero_le_one.trans t.initial.one_le
  have hY : 0 ≤ Y := by unfold Y priceBound; linarith [responseBound_nonneg hU]
  have hUY : t.U ≤ Y := by
    unfold Y priceBound responseBound cutoff
    linarith
  have hsum := t.initial.norm.trans hUY
  have hrs (c : Fin S.N) : |t.rs c| ≤ Y := by
    have hc := single_le_sum (f := fun c => |t.rs c|) (fun _ _ => abs_nonneg _) (mem_univ c)
    have hv : 0 ≤ ∑ j, |t.vs j| := by positivity
    linarith
  have hvs (j : Fin S.p) : |t.vs j| ≤ Y := by
    have hj := single_le_sum (f := fun j => |t.vs j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have hv : 0 ≤ ∑ c, |t.rs c| := by positivity
    linarith
  have hs0 : 0 ≤ t.s := zero_le_one.trans t.hs
  have hk0 : 0 ≤ t.k := zero_le_one.trans t.hk
  have he : 0 ≤ q.e := (sub_nonneg.mpr q.cap_lower).trans q.cap_error
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have hB : 0 < rate t.U (t.s*t.k) :=
    zero_lt_one.trans_le (rate_ge_one t.initial.one_le (mul_nonneg hs0 hk0))
  have hcount := rounded_count t.initial t.rows hs0 t.dim hk0 t.support q.mag q.cap_lower
    q.cap_error q.accurate q.cover q.count hlive (D:=D)
  have hresponse := t.exact_response r v hr
  have hprice := ideal_price t.initial hresponse t.region hr hlive
  have hbound : 7*(S.N+S.p+cutoff t.U) ≤ Y := by
    unfold Y priceBound responseBound
    linarith [t.initial.dim, show 0 ≤ cutoff t.U by unfold cutoff; positivity]
  have hexact : Region S t.rs t.resp t.resp (cutoff t.U) Y t.ε t.LF t.radius :=
    Region.of_exact t.exact_response t.region.cover hbound t.budget.error
      t.region.lip_nonneg t.region.radius_pos t.region.lip
  have hpriceExact := ideal_price t.initial hresponse hexact hr hlive
  have hb := t.region.bounds r v hr hlive
  have hnoise := sampling_noise t.initial t.budget hr hlive (t.resp r v) hresponse
    (show 0 ≤ 1024*q.M^4*q.e+q.e by positivity) q.sample
  have hLambda : 0 ≤ lam Y t.s := by unfold lam; positivity
  have hrespErr : lam Y t.s*t.ε ≤ allowance t.ζ K := calc
    _ ≤ lam Y t.s * localError t.ζ K (lam Y t.s) :=
      mul_le_mul_of_nonneg_left t.budget.error_le hLambda
    _ ≤ (1 + lam Y t.s) * localError t.ζ K (lam Y t.s) :=
      mul_le_mul_of_nonneg_right (by linarith) (localError_pos t.budget.gap hLambda K).le
    _ = _ := by unfold localError; field_simp
  have hstep := drift_general hr t.solution (t.resp r v) (t.approx r v) hresponse
    (t.region.off r v hr hlive) hY hs0 t.rows hrs hvs
    (fun i c => (hb i c).1) (fun i c => (hb i c).2.1)
    (fun i j => by simpa only [optStep,Fin.addCases_right] using hpriceExact (Fin.natAdd S.p i) j)
    (fun i j => by simpa only [optStep,Fin.addCases_right] using hprice (Fin.natAdd S.p i) j)
    (t.region.close r v hr hlive) t.budget.error hB hcount.1 (q.select r v) hd hcount.2
  let f (x : Draw D) := match q.select r v x with
    | none => (r,v)
    | some l => S.optStep (t.approx r v) r v l
  have hstep' : (∑ x : Draw D, ((Law.uniform (Draw D)).mass x : ℝ) *
      S.lyap t.rs t.vs (f x).1 (f x).2) ≤
      (1-S.mu/rate t.U (t.s*t.k))*S.lyap t.rs t.vs r v+3*allowance t.ζ K := by
    have hn : (δ / Fintype.card (Draw D)) *
        (∑ l, (S.lyap t.rs t.vs (S.optStep (t.resp r v) r v l).1
          (S.optStep (t.resp r v) r v l).2 + S.lyap t.rs t.vs r v)) ≤
        2*allowance t.ζ K := hnoise
    refine le_trans ?_ ((add_le_add (add_le_add
      (le_refl ((1-S.mu/rate t.U (t.s*t.k))*S.lyap t.rs t.vs r v)) hn)
      hrespErr).trans_eq (by ring))
    convert hstep using 1 <;> try rfl
    apply sum_congr rfl
    intro x _
    cases hx : q.select r v x <;> simp [f,hx]
  have hpoint (x : Draw D) : S.lyap t.rs t.vs (q.step r v rounded x).1
      (q.step r v rounded x).2 ≤ S.lyap t.rs t.vs (f x).1 (f x).2 +
        allowance t.ζ K := by
    have hp := price_error t.initial hresponse t.region hr hlive rounded q.nonneg q.guard hc
      (q.select r v) x
    have hprice' : S.lyap t.rs t.vs (q.step r v rounded x).1
        (q.step r v rounded x).2 ≤ S.lyap t.rs t.vs (f x).1 (f x).2 +
          4*(priceBound t.U+1)*q.p := by
      cases hx : q.select r v x <;>
        simpa [f,hx,Precision.step] using hp
    exact hprice'.trans (add_le_add_right q.price _)
  exact (uniform_drift_add hpoint hstep').trans_eq (by ring)

end BlockFlow.Ipm.Nonlinear.Cap.Stored
