import BlockFlow.Block.Certificate
import BlockFlow.Ipm.CenterGap

/-! # Feasible block flows and prices at the final center

The exit proof is split at the exact center. This file establishes
the reference gap for any smooth costs and the existence of certificates.
It gives no running time or procedure for computing a center.
-/
namespace BlockFlow.BlockInstance

open Gen.Curvature Ipm Ipm.Certificate Ipm.CenterGap Ipm.Driver

variable {I : BlockInstance} {L τ ε δ : ℝ}

-- Sketch: Undo the lower-bound shift in the flow and balance rows.
theorem strict_flowBack {X : I.Coord → ℝ} (hs : I.OnSlice X) (hx : I.Pos X) :
    I.StrictlyFeasible (flowBack I X) := by
  constructor
  · intro e
    have h : I.flowOf X e + I.slackOf X e = I.upper e - I.lower e := hs (.inr (.inl e))
    have h₁ : 0 < I.flowOf X e := hx (.inl e)
    have h₂ : 0 < I.slackOf X e := hx (.inr (.inl e))
    unfold flowBack
    constructor <;> linarith
  · intro v
    change I.G.inflow (I.flowOf X + I.lower) v = _
    have h : I.G.inflow (I.flowOf X) v = I.demand v - I.G.inflow I.lower v := hs (.inl v)
    rw [Digraph.inflow_add, h, sub_add_cancel]

-- Sketch: Use the positive center of the zero-penalty stage, recover prices
-- by stationarity, and apply the barrier gap identity for arbitrary gradients.
theorem exists_center_gap_of_gradient
    (hc : Center.HasCostGrad I (costGrad I.totalCost)) {f₀ : Fin I.m → ℝ}
    (hf₀ : I.StrictlyFeasible f₀) (hτ : 0 < τ) :
    ∃ f p, I.StrictlyFeasible f ∧ I.objective f - I.lowerBound f p ≤ I.nu / τ := by
  let stage : I.Stage := ⟨τ, fun _ => 0⟩
  have hok : Center.StageOK I stage (costGrad I.totalCost) :=
    ⟨hτ, fun _ => le_rfl, hc, ⟨_, hf₀⟩⟩
  obtain ⟨X,hX,_⟩ := Center.exists_unique_center hok
  obtain ⟨y,hy⟩ := Center.center_prices hok hX
  exact ⟨flowBack I X, vertexPrices I y τ, strict_flowBack hX.1 hX.2.1,
    center_gap _ stage hτ (fun _ => rfl) hX.2.1 hX.1 hy⟩

theorem exists_center_gap (hc : I.SmoothCosts L) {f₀ : Fin I.m → ℝ}
    (hf₀ : I.StrictlyFeasible f₀) (hτ : 0 < τ) :
    ∃ f p, I.StrictlyFeasible f ∧ I.objective f - I.lowerBound f p ≤ I.nu / τ :=
  exists_center_gap_of_gradient (hasCostGrad_of_curv hc.total) hf₀ hτ

-- Sketch: At the scale cap the allowed gap is at most δ / 2.
-- The scale cap works also at zero optimum and on an edgeless graph.
theorem certified_of_gap {f : Fin I.m → ℝ} {p : Fin I.n → ℝ}
    (hf : I.StrictlyFeasible f) (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hτ : 0 < τ) (hcap : 8 * I.m ≤ τ * δ)
    (hg : I.objective f - I.lowerBound f p ≤ I.nu / τ + δ / 8) :
    I.Certified ε δ f p := by
  have hnu : I.nu / τ ≤ 3 * δ / 8 := by
    rw [div_le_iff₀ hτ]
    unfold nu
    linarith only [hcap]
  have hgap : I.objective f - I.lowerBound f p ≤ δ / 2 := by linarith only [hg, hnu]
  have h₁ := mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ 1 + ε)
  have h₂ := mul_nonneg he (I.objective_nonneg fun e => (hf.1 e).1.le)
  have h₃ := mul_le_mul_of_nonneg_right he' hd.le
  exact ⟨hf, by linarith only [h₁, h₂, h₃]⟩

-- Sketch: Choose a scale strictly above the cap to cover m = 0 as well.
theorem exists_certified_of_gradient
    (hc : Center.HasCostGrad I (costGrad I.totalCost)) {f₀ : Fin I.m → ℝ}
    (hf₀ : I.StrictlyFeasible f₀) (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 < δ) :
    ∃ f p, I.Certified ε δ f p := by
  let τ := (8 * (I.m : ℝ) + 1) / δ
  have ht : 0 < τ := by unfold τ; positivity
  have hcap : 8 * I.m ≤ τ * δ := by
    unfold τ
    rw [div_mul_cancel₀ _ hd.ne']
    linarith
  obtain ⟨f,p,hf,hg⟩ := exists_center_gap_of_gradient hc hf₀ ht
  exact ⟨f,p, certified_of_gap hf he he' hd ht hcap (hg.trans (by linarith))⟩

theorem exists_certified (hc : I.SmoothCosts L) {f₀ : Fin I.m → ℝ}
    (hf₀ : I.StrictlyFeasible f₀) (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 < δ) :
    ∃ f p, I.Certified ε δ f p :=
  exists_certified_of_gradient (hasCostGrad_of_curv hc.total) hf₀ he he' hd

end BlockFlow.BlockInstance
