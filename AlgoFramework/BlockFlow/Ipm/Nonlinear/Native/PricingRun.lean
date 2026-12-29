import BlockFlow.Ipm.Nonlinear.Native.PricingScan
import BlockFlow.Ipm.Nonlinear.Native.PricingFinish

/-! # Native evaluation and price certification in one memory

The program first computes the loads, cost and gradient. The edge
scan reuses the resulting bank, and a final comparison records
whether the proposed price certificate passes. -/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal IndexedExpr
open Applications Applications.Circuit.Reverse.Native
open Gen.Curvature

variable {I : BlockInstance} {c : Circuit I.J} {f : Fin I.m → ℝ}
    {y : Fin I.n → ℝ} {ε δ : ℝ} {r base p : ℕ} {t u : Memory}

def code (r : ℕ) :=
  ((Objective.code r).thenDo (Certificate.code (r+28))).thenDo (finish r)

def writes (I : BlockInstance) (c : Circuit I.J) (r base i : ℕ) :=
  (Objective.writes I c r base i ∨ region r i) ∨ finishWrites r i

/-- The price check does not assume that the claimed lower bound is valid.
The output records the objective, the evaluated bound and the comparison. -/
theorem Input.runs (h : Input I c f y ε δ r base p t) (hc : c.SafeAtZero)
    (he : c.cost = I.totalCost) (hx : I.load f ∈ posOrthant) :
    ∃ v w, w ≤ 117*I.m + 30*I.J + 189*c.size + 23 ∧ (code r).Runs sem t v w ∧
      Result r (I.objective f) (I.lowerBound f y) ε δ v ∧
      PreservesOutside t v (writes I c r base) := by
  obtain ⟨a,k,hk,ha,ho,hg,hf⟩ := h.objective.runs hc hx
  rw [he] at ho hg
  have hb := h.gap
  have hkeep := protect I c hf
  have hi := h.scan hkeep hg
  obtain ⟨b,hb',hs,hf',_⟩ := hi.runs_lowerBound rfl
  have keep : ∀ i, r+59 ≤ i → i < base → b.read i = t.read i := by
    intro i hl hu
    refine (hf' i ?_).trans (hkeep i (by omega) hu)
    intro h
    have := region_bounds (r := r) h
    omega
  have hv : b.read (Objective.valueCell I c base) = I.objective f := by
    refine (hf' _ ?_).trans ho
    intro hn
    have haddr := region_bounds (r := r) hn
    have : base ≤ Objective.valueCell I c base := Nat.le_add_right base _
    omega
  obtain ⟨v,hv',hout,hframe⟩ := finish_runs
    ((keep _ (by omega) (by omega)).trans h.pointer) hv hs
    ((keep _ (by omega) (by omega)).trans h.relative)
    ((keep _ (by omega) (by omega)).trans h.additive)
  exact ⟨v,k+(86*I.m+9)+7,by omega,(ha.thenDo hb').thenDo hv',hout,
    (hf.trans hf').trans hframe⟩

/-- For an interior feasible flow, acceptance certifies
the objective against OPT and against the dual price. -/
theorem sound {L : ℝ} (hc : I.SmoothCosts L) (hf : I.StrictlyFeasible f)
    (he : 0 ≤ ε) (hr : Result r (I.objective f) (I.lowerBound f y) ε δ u)
    (ha : u.read (r+60) = 0) :
    I.objective f ≤ (1+ε)*Ipm.Certificate.dual I y + δ ∧
    I.objective f ≤ (1+ε)*I.OPT + δ := by
  have h : I.Certified ε δ f y := ⟨hf,(accepted hr).mp ha⟩
  exact (h.sound hc he).2

end BlockFlow.Ipm.Nonlinear.Native.Pricing
