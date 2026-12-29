import BlockFlow.Ipm.Nonlinear.Cap.Stored.OfCall
import BlockFlow.Ipm.Nonlinear.Refine.LocalRegular
import BlockFlow.Ipm.Nonlinear.Cache.Grouped
import BlockFlow.Ipm.Nonlinear.Oracle.LocalGradient
import BlockFlow.Ipm.Scalar

/-! # The response radius and live iterate bounds -/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic BlockSolver.Inexact Ellipsoid.Solver.Dense
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset
open BlockFlow.Gen.Curvature Oracle.ScaledProbe
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

noncomputable def R := responseBound (initialBound c)
noncomputable def margin := blockRadius c k / 2
noncomputable def tolerance := rootError (initialBound c) k (callPlan c k)
noncomputable def B (i : Fin c.saddle.q) := bits c.saddle i (R c) (tolerance c k/3)
    (margin c k) (blockLip c k) + 1

theorem radius_pos : 0 < R c := by
  unfold R responseBound cutoff
  linarith [initialBound_one c]

theorem tolerance_pos : 0 < tolerance c k := by
  have hU : 0 ≤ initialBound c := zero_le_one.trans (initialBound_one c)
  have hY : 0 ≤ priceBound (initialBound c) := by unfold priceBound responseBound cutoff; positivity
  exact rootError_pos (S:=c.saddle) hU hY (callRadius_pos c) c.valid.eta_pos (callLip_nonneg c)
    (by positivity)

theorem live_bounds {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ}
    (hr : c.saddle.Dom r) (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (i : Fin c.saddle.q) (hk : BlockWidth I k) :
    Regular c.saddle i (callResponse c r v i) (2*margin c k) (blockLip c k) ∧
      5*c.saddle.bCoef r i+1 ≤ R c ∧ (∀ j, |r j| ≤ R c) ∧
      (∀ j : Fiber c.saddle i, |rhs c.saddle i r v j.val| ≤
        (2*overlap+3)*R c) := by
  obtain ⟨rs,vs,_,hu⟩ := call_initial c
  have hu0 : 0 ≤ initialBound c := zero_le_one.trans hu.one_le
  have hw := callResponse_spec c r v hr i
  have hreg := call_regular c k hk hr hlive hw
  have hρ : 2*margin c k = blockRadius c k := by unfold margin; ring
  rw [← hρ] at hreg
  refine ⟨hreg,?_,?_,?_⟩
  · have hcard : c.saddle.blockDim i ≤ c.saddle.N := by unfold blockDim; exact (card_filter_le _ _).trans_eq (by simp)
    have hdim : (c.saddle.blockDim i : ℝ) ≤ initialBound c := by
      have hc : (c.saddle.blockDim i : ℝ) ≤ c.saddle.N := by exact_mod_cast hcard
      linarith [hu.dim,Nat.cast_nonneg (α:=ℝ) c.saddle.p]
    have hn : (∑ j with c.saddle.blk j = i, |r j|) ≤ cutoff (initialBound c) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _=>abs_nonneg _).trans
        ((le_add_of_nonneg_right (by positivity)).trans hlive.le)
    have hb : c.saddle.bCoef r i ≤ initialBound c+cutoff (initialBound c) :=
      add_le_add hdim hn
    unfold R responseBound cutoff at *
    linarith [hu.one_le]
  · intro j
    have hn := single_le_sum (f:=fun j=>|r j|) (fun _ _=>abs_nonneg _) (mem_univ j)
    have hv : 0≤∑ j, |v j| := by positivity
    unfold R responseBound cutoff at *
    linarith
  · intro j
    have hrc : |r j.val| ≤ R c := by
      have hn := single_le_sum (f:=fun j=>|r j|) (fun _ _=>abs_nonneg _) (mem_univ j.val)
      have hv : 0≤∑ j, |v j| := by positivity
      unfold R responseBound cutoff at *
      linarith
    have hpred (j : Fin c.saddle.p) : |c.saddle.predict r v j| ≤ R c := by
      have hn := single_le_sum (f:=fun j=>|v j|) (fun _ _=>abs_nonneg _) (mem_univ j)
      have hr : 0≤∑ j, |r j| := by positivity
      have hp := (c.saddle.predict_close r v j).2
      unfold aCoef at hp
      unfold R responseBound cutoff at *
      linarith [hu.one_le]
    have hrow := (system_rowSupport_with c.reply.property.overlap :
      c.saddle.RowSupport _)
    have hm : |c.saddle.Mv (c.saddle.predict r v) j.val| ≤ (2*overlap+1)*R c := calc
      _ ≤ ∑ l, |c.saddle.M j.val l * c.saddle.predict r v l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |c.saddle.M j.val l| * R c := sum_le_sum fun l _=>by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpred l) (abs_nonneg _)
      _ = (∑ l, |c.saddle.M j.val l|)*R c := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hrow.mass j.val) (radius_pos c).le
    have hh := (abs_H_le_abs _).trans hrc
    have hmu : |c.saddle.mu * H (r j.val)| ≤ R c := by
      rw [abs_mul,abs_of_pos c.saddle.mu_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) c.saddle.mu_le_one).trans hh
    have hnum := (abs_sub _ _).trans (add_le_add hm hmu)
    have hb := rate_ge_one c.saddle i r v j
    unfold rhs
    have hdiv : |(c.saddle.Mv (c.saddle.predict r v) j.val - c.saddle.mu*H (r j.val)) /
        c.saddle.blockRate r v i| ≤ (2*overlap+1)*R c+R c := by
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le hb)]
      exact (div_le_self (abs_nonneg _) hb).trans hnum
    exact ((abs_add_le _ _).trans (add_le_add hh hdiv)).trans_eq (by ring)

end BlockFlow.Ipm.Nonlinear.Cache.Live
