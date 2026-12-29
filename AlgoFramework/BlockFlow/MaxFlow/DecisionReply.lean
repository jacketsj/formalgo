import BlockFlow.MaxFlow.Decide
import BlockFlow.MaxFlow.RoundingDepth
import BlockFlow.Algo.Ipm

/-!
# L7: certified threshold replies

The IPM solves the reduced objective to factor two plus 1/4.
The exactly balanced flow has the uniform margin guaranteed by L6,
so the A4a dyadic rounding error at decisionRoundBits is small
enough for A4b. The decision's positive reply carries an integral flow
witness, and its negative reply excludes all real flows of that value.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Ipm.Driver

variable (P : Input)

/-- A certified answer to one threshold query. -/
inductive DecisionReply (F : ℕ)
  | yes (flow : Fin P.m → ℕ) (valid : P.IsFlow flow) (value_eq : P.value flow = F)
  | no (infeasible : ¬ P.RealFeasible F)

/-- Apply A4b using the actual precision, margin and numerical solver
accuracy of the decision-instance IPM. -/
-- Sketch: Its feasible balanced flow has the required bounds and
-- integer RHS; substitute decisionRoundBits_bounds into decide_sound.
theorem solved_decision (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    {out : ExitResult (P.reduced F hcap)}
    (hsol : Solved 1 (1 / 4) out) (hmargin : Margin (exitMargin P.decisionScale) out) :
    ((P.reduced F hcap).objective out.flow < 1 / 2 → P.Feasible F) ∧
      (1 / 2 ≤ (P.reduced F hcap).objective out.flow → ¬ P.RealFeasible F) := by
  have hbal : ∀ v, P.redGraph.inflow out.flow v = (P.demandInt F v : ℝ) := by
    intro v
    have hv := hsol.1.2 v
    change P.redGraph.inflow out.flow v = (P.reduced F hcap).demand v at hv
    rwa [P.reduced_demand_int] at hv
  have hmargin' : ∀ e, exitMargin P.decisionScale ≤ out.flow e ∧
      out.flow e ≤ (P.redHi F e : ℝ) - exitMargin P.decisionScale := by
    intro e
    have he := hmargin e
    change 0 + exitMargin P.decisionScale ≤ out.flow e ∧
      out.flow e ≤ (P.reduced F hcap).upper e - exitMargin P.decisionScale at he
    rw [zero_add, P.reduced_upper_int] at he
    exact he
  have hgap : (P.reduced F hcap).objective out.flow ≤ 2 * (P.reduced F hcap).OPT + 1 / 4 := by
    have hh := hsol.2
    norm_num at hh
    exact hh
  obtain ⟨hb, hb2⟩ := P.decisionRoundBits_bounds F hF hcap
  exact P.decide_sound F hcap out.flow hbal hmargin' hgap P.decisionRoundBits hb hb2

/-- Choose the threshold reply using the prescribed objective test.
The accepted branch uses the integral witness of the A4a/A4b
rounding theorem. The implementation will compute this witness
using the rounding services. -/
noncomputable def solvedReply (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (out : ExitResult (P.reduced F hcap))
    (hsol : Solved 1 (1 / 4) out) (hmargin : Margin (exitMargin P.decisionScale) out) :
    P.DecisionReply F := by
  classical
  have hdec := P.solved_decision F hF hcap hsol hmargin
  by_cases hlt : (P.reduced F hcap).objective out.flow < 1 / 2
  · exact .yes (Classical.choose (hdec.1 hlt)) (Classical.choose_spec (hdec.1 hlt)).1
      (Classical.choose_spec (hdec.1 hlt)).2
  · exact .no (hdec.2 (le_of_not_gt hlt))

end BlockFlow.MaxFlow.Input
