import BlockFlow.MaxFlow.GridDecisionExit
import BlockFlow.MaxFlow.GridIntegralPlan

/-!
# L7: executable positive reply after grid exit

The exact grid exit supplies the numerator to binary rounding.
Its graph is the reduction of the original stored graph. Once
the outward test is accepted, the positive decision branch
returns the integral witness from the charged recovery plan.
The same bit count works at every threshold.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature
open BlockFlow.Gen.ForestRouting

variable (P : Input)

/-- The accepted positive exit yields an actual integral flow
from its already represented grid numerator. -/
-- Sketch: Outward acceptance certifies the feasible solved grid;
-- the positive objective test permits integral recovery on that
-- numerator. The negative branch uses the approximate optimum.
theorem decision_grid_integral (x : Euler.Input P.n P.m) (hx : storedGraph x = P.G)
    (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (T : Finset (Fin P.redEdges))
    (hT : MaxSpanningForest P.redGraph
      (fun e => min ((P.reduced F hcap).flowOf s.X e) ((P.reduced F hcap).slackOf s.X e)) T)
    (N : Vector ℤ P.redEdges)
    (hN : vectorFn N = (P.decisionGridInput F hcap s).flowNum T)
    (hpass : let out := (P.decisionGridInput F hcap s).result T
      let upper := (OutwardCertificateInput.ofGrid (costGrad (P.reduced F hcap).totalCost)
        out P.decisionScale).upper 1
      upper ≤ 1 / 4) :
    let out := (P.decisionGridInput F hcap s).result T
    let f := vectorFn (P.gridIntegralPlan x (exitGridBits P.decisionScale) N).value
    ((P.reduced F hcap).objective out.flow < 1 / 2 → P.IsFlow f ∧ P.value f = F) ∧
      (1 / 2 ≤ (P.reduced F hcap).objective out.flow → ¬ P.RealFeasible F) := by
  have hh := P.decision_grid_exit F hF hcap hs T hT
  have hsol := outward_exit_correct (by norm_num : (0 : ℝ) ≤ 1) hh.1 hh.2.2.2 hpass
  refine ⟨?_, (P.decision_grid_accepted F hF hcap hs T hT hpass).2⟩
  intro hc
  apply P.gridIntegralPlan_of_solution x hx F hcap (exitGridBits P.decisionScale) N
    (f := ((P.decisionGridInput F hcap s).result T).flow)
  · rw [hN]
    exact P.decisionGridInput_flow F hcap s T
  · exact hsol.1
  · exact hc

/-- The integral witness recovery meets a uniform bound over the
decision thresholds, using the common grid depth. -/
-- Sketch: Substitute the decision scale's bit count in the general rounding bound.
theorem decision_grid_integral_work (x : Euler.Input P.n P.m) (N : Vector ℤ P.redEdges) :
    (P.gridIntegralPlan x (exitGridBits P.decisionScale) N).cost ≤
      162 * (exitGridBits P.decisionScale + 1) * (P.n + P.m + 1) :=
  (P.gridIntegralPlan_cost x (exitGridBits P.decisionScale) N).trans
    (P.gridIntegralBudget_linear (exitGridBits P.decisionScale))

end BlockFlow.MaxFlow.Input
