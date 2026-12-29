import BlockFlow.Ipm.Nonlinear.Setup.Scale
import BlockFlow.Ipm.Nonlinear.Parameters.Schedule
import BlockFlow.Ipm.Nonlinear.Adaptive.Services
import BlockFlow.Ipm.Nonlinear.Concrete.Load
import BlockFlow.Block.Components.Instance

/-! # Read the starting flow and set up the dyadic schedule -/
namespace BlockFlow.Ipm.Nonlinear.Setup

open Engine Spec Parameters Impl.Fair

variable {V : Type} {m : ℕ}

open Gen Concrete Adaptive

variable {J K : ℕ} {layout : CostTable.Layout J K}

def inputM [Inhabited V] (n : ℕ) (group : Fin m → Fin J) (lo hi a f : Fin m → V)
    (L ε δ : V) (calls : CostTable.Calls layout V) (fuel : ℕ) :
    Method (OpRet V) (Option (ScaleOutput V)) := do
  let x ← loadM group lo a f
  let cost ← CostTable.fullM layout calls x
  let r ← scaleM n lo hi a f L ε δ cost.1
  scheduleM r fuel

def inputFee (m J K T fuel : ℕ) :=
  (1+3*m) + (CostTable.fullFee J K T + ((1 + (13*m + (m + 14))) + (2*fuel+52)))

theorem input_within [Inhabited V] (n : ℕ) (group : Fin m → Fin J) (lo hi a f : Fin m → V)
    (L ε δ : V) (calls : CostTable.Calls layout V) (fuel hCost T : ℕ)
    {key : Fin J → Fin K} (h : CostTable.Valid layout key)
    (hc : ∀ b z, (calls b z).Accounts (opFee hCost) (fun r t => r.cost + t ≤ T)) :
    (inputM n group lo hi a f L ε δ calls fuel).Within (opFee hCost) (inputFee m J K T fuel) :=
  (loadM_within group lo a f hCost).bind fun x =>
    (CostTable.fullM_within h calls x hCost T hc).bind fun cost =>
      (scale_within n lo hi a f L ε δ cost.1 hCost).bind fun r =>
        scheduleM_within r fuel hCost

-- Sketch: The starting flow is strictly feasible, so every local
-- input is positive. Its cost therefore agrees with the model.
theorem input_eval {I : BlockInstance} {f : Fin I.m → ℝ} (L ε δ : ℝ)
    (hf : I.StrictlyFeasible f) (hs : I.SmoothCosts L) (c : Costs I) (fuel : ℕ) :
    evalExact (inputM I.n I.group I.lower I.upper I.coeff f L ε δ c.calls fuel) =
      let r := max 2 (I.R f L ε δ)
      if scaleBits r ≤ fuel then some (scaleSource r) else none := by
  rw [inputM, evalExact_bind, loadM_eval, evalExact_bind,
    CostTable.fullM_curvature I c.valid c.ranks c.ranked c.calls c.correct hs.total _ hf.positive,
    evalExact_bind]
  change evalExact (scheduleM (evalExact (scaleM _ _ _ _ _ _ _ _ (I.objective f))) fuel) = _
  rw [scale_eval, scheduleM_eval]

end BlockFlow.Ipm.Nonlinear.Setup
