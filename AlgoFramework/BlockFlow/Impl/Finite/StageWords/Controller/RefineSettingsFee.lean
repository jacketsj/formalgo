import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalBill
import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyCorrect
import BlockFlow.Impl.Settings.Words.Execution.Work

/-! Uniform actual shape settings work for every represented
family of the guarded hierarchy service. Project the actual
shape before invoking its checked scalar circuit theorem. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Gen BlockFlow.MaxFlow.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: The original family-local scalar shape has the
-- actual family count, public bits and remaining stage rank.
-- The graph's all-path shape bound establishes the independent
-- settings scalar circuit work theorem at that precise input.
theorem settingsFee_source (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalStage b.ell c)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2) :
    Words.Execution.fee (settingInput (sourceFamily P b S c q cfg xs i f))≤ settingsBill cfg.1 b.ell := by
  have hAdeq := (settings_bounds P b S c q cfg xs i f F hF hcap hb hc hf hC).1
  have he : 1≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hsize := (P.reduced_sizePow F hF hcap b hb).trans (Nat.pow_le_pow_right (by decide : 0<2) (show b.ell≤35*b.ell by omega))
  have hm : P.redEdges≤ BlockFlow.Impl.Online.bound b.ell := (Nat.le_add_left _ _).trans hsize
  have hL := hf.1.trans (Nat.mul_le_mul_left _ hsize)
  rw [settingInput_source] at hAdeq ⊢
  exact Words.Execution.fee_hierarchy ((cfg.1,cfg.2.2),P.redEdges,b.ell,c.left,f.count) hAdeq he hm hc.1 hL

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
