import BlockFlow.Ipm.Nonlinear.Cap.Stored.Drift
import BlockFlow.Ipm.Nonlinear.Cache.Run

/-! # Capped trials on a concrete representation

A client supplies the observation, the update and one local simulation.
The analysis derives domain preservation, drift, block charge and the
residual test. The caller can keep auxiliary state across draws. -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]

variable {t : Trial S D K} (q : Precision t)
open BlockFlow.Gen BlockFlow.Algo

variable {C : Type} (obs : C → (Fin S.N → ℝ) × (Fin S.p → ℝ)) (update : C → Draw D → C)

noncomputable def Trial.process (plan : Trial S D K) : Process (Draw D) C where
  stop z := decide (cutoff plan.U ≤ (∑ c, |(obs z).1 c|) + ∑ j, |(obs z).2 j|)
  step := update

noncomputable def Precision.fee (z : C) (x : Draw D) : ℕ :=
  Cache.blockCharge S (q.select (obs z).1 (obs z).2 x)

/-- One local transition is enough for the entire capped retry guarantee. -/
def Precision.Realizes (Inv : C → Prop) : Prop :=
  ∀ z, Inv z → S.Dom (obs z).1 →
    (∑ c, |(obs z).1 c|) + ∑ j, |(obs z).2 j| < cutoff t.U →
    ∃ rounded, q.Close (obs z).1 (obs z).2 rounded ∧
      ∀ x, Inv (update z x) ∧ obs (update z x) = q.step (obs z).1 (obs z).2 rounded x

-- Sketch: use the budget K from the existing call plan, allocate four
-- error allowances per step and apply projected_almost to this update.
theorem Precision.retry_test (test : C → Prop) {Inv : C → Prop} {start : C}
    (h : q.Realizes obs update Inv) (hstart : Inv start) (hzero : obs start = (0,0))
    (accept : ∀ z, Inv z → S.Dom (obs z).1 →
      (∑ c, |(obs z).1 c|) + ∑ j, |(obs z).2 j| < cutoff t.U →
      Passes S (t.η - slack t.η t.LF t.s) (obs z) → test z)
    (n : ℕ) :
    Almost (draw (Trial.process obs update t) (q.fee obs) start
      test (2/t.k) K n) (fun o => o ≠ none)
      (ENNReal.ofReal ((1/4 : ℝ)^n)) := by
  have hζU : t.ζ ≤ t.U := t.budget.gap_le.trans
    ((min_le_left _ _).trans t.initial.one_le)
  have ha : 0 ≤ allowance t.ζ K := by unfold allowance; positivity [t.budget.gap]
  have hbudget : (K : ℝ) * (4 * allowance t.ζ K) ≤ t.ζ / 16 := calc
    _ ≤ (K+1 : ℝ) * (4 * allowance t.ζ K) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by unfold allowance; field_simp; ring
  let P := Trial.process obs update t
  have hlive (z : C) (hz : P.stop z = false) :
      (∑ c, |(obs z).1 c|) + ∑ j, |(obs z).2 j| < cutoff t.U := by
    exact not_le.mp (of_decide_eq_false hz)
  refine projected_almost t.initial (mul_nonneg (zero_le_one.trans t.hs)
    (zero_le_one.trans t.hk)) t.budget.gap hζU (by positivity : 0 ≤ 4*allowance t.ζ K)
    t.budget.length hbudget P obs Inv start hstart hzero ?_ ?_ ?_
    test (q.fee obs) (by positivity [t.hk]) ?_ ?_ n
  · intro z
    simp [P,Trial.process]
  · intro z hz hd hs x
    obtain ⟨rounded, hc, hstep⟩ := h z hz hd (hlive z hs)
    change Inv (update z x) ∧ S.Dom (obs (update z x)).1
    refine ⟨(hstep x).1,?_⟩
    rw [(hstep x).2]
    exact Driver.gridStep_dom hd (q.select (obs z).1 (obs z).2)
      (t.approx (obs z).1 (obs z).2) rounded (t.region.domain _ _ hd (hlive z hs)) x
  · intro z hz hd hs
    obtain ⟨rounded,hc,hstep⟩ := h z hz hd (hlive z hs)
    have he (x : Draw D) : obs (P.step z x) =
        q.step (obs z).1 (obs z).2 rounded x := (hstep x).2
    simp_rw [he]
    exact q.drift hd (hlive z hs) rounded hc
  · intro z hs
    exact rounded_charge t.initial t.hs t.hk t.budget q.mag q.cap_lower (hlive z hs)
  · intro z hz hd hs hsmall
    apply accept z hz hd (hlive z hs)
    exact passes_tight t.solution t.initial t.rows t.hs t.region t.budget hd (hlive z hs) hsmall.le

theorem Precision.retry {Inv : C → Prop} {start : C}
    (h : q.Realizes obs update Inv) (hstart : Inv start) (hzero : obs start = (0,0))
    (n : ℕ) :
    Almost (draw (Trial.process obs update t) (q.fee obs) start
      (fun z => Passes S t.η (obs z)) (2/t.k) K n) (fun o => o ≠ none)
      (ENNReal.ofReal ((1/4 : ℝ)^n)) := by
  apply q.retry_test obs update _ h hstart hzero _ n
  intro z _ _ _ ht
  have he : t.η - slack t.η t.LF t.s ≤ t.η :=
    sub_le_self _ (by unfold slack; positivity [t.budget.target, t.region.lip_nonneg, t.hs])
  exact ⟨fun j => (ht.1 j).trans he,fun c => (ht.2.1 c).trans he,ht.2.2⟩

end BlockFlow.Ipm.Nonlinear.Cap.Stored
