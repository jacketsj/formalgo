import BlockFlow.Ipm.Nonlinear.Native.PricingInput

/-! # Share the bank of load derivatives with the certificate pass -/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal IndexedExpr
open Applications Applications.Circuit.Reverse.Native
open Gen.Curvature

variable {I : BlockInstance} {c : Circuit I.J} {f : Fin I.m → ℝ}
    {y : Fin I.n → ℝ} {ε δ : ℝ} {r base p : ℕ} {t u : Memory}

theorem Input.scan (h : Input I c f y ε δ r base p t) (hk : kept r base t u)
    (hg : ∀ j, u.read (Objective.gradientCell I c base j) =
      costGrad I.totalCost (I.load f) j) :
    Certificate.Input I (r+28) (r+58) u f (costGrad I.totalCost (I.load f)) y := by
  have hb := h.gap
  refine ⟨by omega,?_,
    h.groups.column hk hb (by omega) (by omega),
    h.lower.column hk hb (by omega) (by omega),
    h.upper.column hk hb (by omega) (by omega),
    h.coeff.column hk hb (by omega) (by omega),
    h.flow.column hk hb (by omega) (by omega),
    h.head.column hk hb (by omega) (by omega),
    h.tail.column hk hb (by omega) (by omega),
    ?_,h.prices.column hk hb (by omega) (by omega),
    (hk _ (by omega) (by omega)).trans h.outBase,
    (hk _ (by omega) (by omega)).trans h.count⟩
  · exact ⟨(hk _ (by omega) (by omega)).trans h.cursor.index,
      (hk _ (by omega) (by omega)).trans h.cursor.limit,
      (hk _ (by omega) (by omega)).trans h.cursor.one⟩
  · refine Certificate.gradientColumn I c (r+28) (r+58) base u _
      ((hk _ (by omega) (by omega)).trans h.gradient) ?_ ?_ hg
    · intro hn
      have := region_bounds (r := r) hn
      omega
    · intro j hn
      have hs := region_bounds (r := r) hn
      rw [Certificate.gradientCell_eq] at hs
      unfold Certificate.gradientBase at hs
      omega

end BlockFlow.Ipm.Nonlinear.Native.Pricing
