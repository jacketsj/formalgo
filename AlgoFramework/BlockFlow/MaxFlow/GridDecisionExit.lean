import BlockFlow.MaxFlow.HierarchyDecision
import BlockFlow.MaxFlow.GridRecovery
import BlockFlow.Ipm.Driver.OutwardTest

/-!
# L7: grid exit and directed test on the actual decision instance

The decision instance has integral shifted demands and zero
lower bounds. Instantiate the common grid exit at its uniform
scale and anchor prices at the source. Its exact repaired
numerators go directly to binary rounding if the accepted
objective is less than one half. Outward-certified acceptance
retains the original factor-two plus quarter guarantee.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature
open BlockFlow.Gen.ForestRouting

variable (P : Input)

/-- The exact grid provider for a reduced decision instance at an
active state, with the source as its price anchor. -/
noncomputable def decisionGridInput (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (s : IpmState (P.reduced F hcap)) : GridExitInput s P.decisionScale P.s :=
  GridExitInput.ofIntegral s P.decisionScale P.s (P.demandInt F) (fun _ => 0)
    (fun v => by
      change (P.demandInt F v : ℝ) =
        (P.reduced F hcap).demand v - P.redGraph.inflow (fun _ => 0) v
      rw [← P.reduced_demand_int F hcap v]
      simp [Digraph.inflow])
    (fun _ => by simp [reduced])

/-- For the integral decision instance the output numerator is on
the grid with exactly the chosen bit count. -/
-- Sketch: Expand decisionGridInput and the grid result.
theorem decisionGridInput_flow (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (s : IpmState (P.reduced F hcap)) (T : Finset (Fin (P.m + (2 * P.n + 2))))
    (e : Fin (P.m + (2 * P.n + 2))) :
    ((P.decisionGridInput F hcap s).result T).flow e =
      ((P.decisionGridInput F hcap s).flowNum T e : ℝ) / 2 ^ exitGridBits P.decisionScale := by
  change ((P.decisionGridInput F hcap s).flowNum T e : ℝ) /
      ((2 ^ exitGridBits P.decisionScale : ℕ) : ℝ) = _
  push_cast
  rfl

/-- The concrete grid exit has the strict solution margin, the tighter
gap, and a valid directed-rounding test value. -/
-- Sketch: Apply the bundled grid exit and outward certificate lemmas
-- to the decision's fixed L=ε=1 and δ=1/4 problem.
theorem decision_grid_exit (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (T : Finset (Fin (P.m + (2 * P.n + 2))))
    (hT : MaxSpanningForest P.redGraph
      (fun e => min ((P.reduced F hcap).flowOf s.X e) ((P.reduced F hcap).slackOf s.X e)) T) :
    let out := (P.decisionGridInput F hcap s).result T
    let upper := (OutwardCertificateInput.ofGrid (costGrad (P.reduced F hcap).totalCost)
      out P.decisionScale).upper 1
    ExitOK (costGrad (P.reduced F hcap).totalCost) (1 / 4) s.st.tau out ∧
      Margin (exitMargin P.decisionScale) out ∧
      (P.reduced F hcap).objective out.flow -
        Ipm.Certificate.certificateValue (P.reduced F hcap)
          (costGrad (P.reduced F hcap).totalCost) out.flow out.price ≤
        (P.reduced F hcap).nu / s.st.tau + (1 / 4) / 16 ∧
      OutwardTestOK (costGrad (P.reduced F hcap).totalCost) 1 (1 / 4) out upper := by
  let d := P.thresholdProblem F hF hcap
  let out := (P.decisionGridInput F hcap s).result T
  have h := d.grid_exit_correct hs (P.decisionGridInput F hcap s) T hT
  have hu := d.outward_testOK out
    (OutwardCertificateInput.ofGrid (costGrad (P.reduced F hcap).totalCost) out P.decisionScale)
  exact ⟨h.1, h.2.1, h.2.2, hu⟩

/-- After acceptance of the outward-rounded test, decide the flow
threshold from the grid exit directly. -/
-- Sketch: The outward test certifies Solved; use its existing integer
-- numerator in grid_solution_decision.
theorem decision_grid_accepted (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (T : Finset (Fin (P.m + (2 * P.n + 2))))
    (hT : MaxSpanningForest P.redGraph
      (fun e => min ((P.reduced F hcap).flowOf s.X e) ((P.reduced F hcap).slackOf s.X e)) T)
    (hpass : let out := (P.decisionGridInput F hcap s).result T
     let upper := (OutwardCertificateInput.ofGrid (costGrad (P.reduced F hcap).totalCost)
       out P.decisionScale).upper 1
     upper ≤ 1 / 4) :
    let out := (P.decisionGridInput F hcap s).result T
    ((P.reduced F hcap).objective out.flow < 1 / 2 → P.Feasible F) ∧
      (1 / 2 ≤ (P.reduced F hcap).objective out.flow → ¬ P.RealFeasible F) := by
  have hh := P.decision_grid_exit F hF hcap hs T hT
  have hsol := outward_exit_correct (by norm_num : (0 : ℝ) ≤ 1) hh.1 hh.2.2.2 hpass
  exact P.grid_solution_decision F hcap (exitGridBits P.decisionScale)
    ((P.decisionGridInput F hcap s).flowNum T) (P.decisionGridInput_flow F hcap s T) hsol

end BlockFlow.MaxFlow.Input
