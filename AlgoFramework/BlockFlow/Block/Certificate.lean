import BlockFlow.Ipm.Driver.StageCost
import BlockFlow.Ipm.Driver.ExitCandidate

/-! # Block-convex flow certificates

Equation (3) in the paper uses only the reported flow, prices, costs and
gradients. The certificate does not need the optimum or an IPM trace.
Strict interiority ensures that all gradients are evaluated at positive loads.
-/
namespace BlockFlow.BlockInstance

open Gen.Curvature Ipm Ipm.Certificate Ipm.Driver

variable (I : BlockInstance)

/-- All blocks satisfy the same curvature bound on the positive orthant. -/
def SmoothCosts (L : ℝ) : Prop := 1 ≤ L ∧ ∀ B, CurvatureBound L (I.cost B)

/-- The price certificate in the original, unshifted coordinates. -/
noncomputable def lowerBound (f : Fin I.m → ℝ) (p : Fin I.n → ℝ) : ℝ :=
  certificateValue I (costGrad I.totalCost) f p

/-- A checkable success condition for an interior answer. -/
def Certified (ε δ : ℝ) (f : Fin I.m → ℝ) (p : Fin I.n → ℝ) : Prop :=
  I.StrictlyFeasible f ∧ I.objective f ≤ (1 + ε) * I.lowerBound f p + δ

variable {I} {L ε δ : ℝ} {f : Fin I.m → ℝ} {p : Fin I.n → ℝ}

theorem SmoothCosts.total (hc : I.SmoothCosts L) : CurvatureBound L I.totalCost :=
  curvatureBound_finsum hc.1 hc.2

theorem StrictlyFeasible.feasible (hf : I.StrictlyFeasible f) : I.Feasible f :=
  ⟨fun e => ⟨(hf.1 e).1.le, (hf.1 e).2.le⟩, hf.2⟩

theorem StrictlyFeasible.positive (hf : I.StrictlyFeasible f) : I.load f ∈ posOrthant :=
  fun j => Start.liftStart_pos hf (.inr (.inr j))

-- Sketch: Use the tangent inequality up to the boundary and weak duality.
theorem lowerBound_le_dual_of_gradient
    (hc : Center.HasCostGrad I (costGrad I.totalCost)) (hf : I.StrictlyFeasible f)
    (p : Fin I.n → ℝ) : I.lowerBound f p ≤ dual I p :=
  certificate_le_dual I _ f p hf.2
    (subgradient_at_positive hc hf.positive)

theorem lowerBound_le_dual (hc : I.SmoothCosts L) (hf : I.StrictlyFeasible f)
    (p : Fin I.n → ℝ) : I.lowerBound f p ≤ dual I p :=
  lowerBound_le_dual_of_gradient (hasCostGrad_of_curv hc.total) hf p

-- Sketch: The computed lower bound lies below the dual value and hence OPT.
theorem Certified.sound_of_gradient (h : I.Certified ε δ f p)
    (hc : Center.HasCostGrad I (costGrad I.totalCost)) (he : 0 ≤ ε) :
    I.Feasible f ∧ I.objective f ≤ (1 + ε) * dual I p + δ ∧
      I.objective f ≤ (1 + ε) * I.OPT + δ := by
  have hf := h.1.feasible
  have hd := h.2.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (lowerBound_le_dual_of_gradient hc h.1 p)
      (by linarith : 0 ≤ 1 + ε)) δ)
  exact ⟨hf, hd, hd.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (dual_le_OPT I p ⟨f,hf⟩) (by linarith : 0 ≤ 1 + ε)) δ)⟩

theorem Certified.sound (h : I.Certified ε δ f p) (hc : I.SmoothCosts L) (he : 0 ≤ ε) :
    I.Feasible f ∧ I.objective f ≤ (1 + ε) * dual I p + δ ∧
      I.objective f ≤ (1 + ε) * I.OPT + δ :=
  Certified.sound_of_gradient h (hasCostGrad_of_curv hc.total) he

end BlockFlow.BlockInstance
