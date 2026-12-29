import BlockFlow.MaxFlow.DecisionReply
import BlockFlow.Ipm.Driver.ForestGrid

/-!
# L7: integral recovery directly from the exit numerator

The rounded L6 exit is already exactly balanced on a dyadic grid.
If its reduced objective is below one half, the integer numerator
satisfies the hypotheses of feasible_of_dyadic. Thus the L7
implementation can pass that numerator directly to binary rounding.
The negative decision still uses the approximate optimum bound.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Ipm.Driver

variable (P : Input)

/-- A feasible grid solution below the decision threshold has an
integral flow witness, without a second dyadic repair. -/
-- Sketch: Transfer feasibility to the numerator using its common
-- denominator and integer data. The auxiliary numerator sum is
-- less than half the denominator, hence less than the denominator.
theorem feasible_of_grid_solution (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (b : ℕ) (N : Fin (P.m + (2 * P.n + 2)) → ℤ)
    {f : Fin (P.m + (2 * P.n + 2)) → ℝ}
    (hgrid : ∀ e, f e = (N e : ℝ) / 2 ^ b)
    (hf : (P.reduced F hcap).Feasible f)
    (hcost : (P.reduced F hcap).objective f < 1 / 2) : P.Feasible F := by
  let μ : ℝ := 2 ^ b
  have hμ : 0 < μ := by unfold μ; positivity
  have hlo (e : Fin (P.m + (2 * P.n + 2))) : 0 ≤ N e := by
    have h := (hf.1 e).1
    change (0 : ℝ) ≤ f e at h
    rw [hgrid e, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ b), zero_mul] at h
    exact_mod_cast h
  have hhi (e : Fin (P.m + (2 * P.n + 2))) : N e ≤ (2 : ℤ) ^ b * P.redHi F e := by
    have h := (hf.1 e).2
    rw [hgrid, P.reduced_upper_int, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)] at h
    exact_mod_cast (by simpa [mul_comm] using h :
      (N e : ℝ) ≤ (2 : ℝ) ^ b * (P.redHi F e : ℝ))
  have hfFun : f = fun e => (N e : ℝ) / μ := funext hgrid
  have hin (v : Fin P.n) : P.redGraph.inflow N v = (2 : ℤ) ^ b * P.demandInt F v := by
    have h := hf.2 v
    change P.redGraph.inflow f v = (P.reduced F hcap).demand v at h
    rw [hfFun, inflow_grid, P.reduced_demand_int] at h
    have h' := (div_eq_iff hμ.ne').mp h
    exact_mod_cast (by simpa [μ, mul_comm] using h' :
      ((P.redGraph.inflow N v : ℤ) : ℝ) = (2 : ℝ) ^ b * (P.demandInt F v : ℝ))
  have hcostN : (∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k)) < (2 : ℤ) ^ b := by
    rw [P.objective_eq] at hcost
    -- Express the objective as the sum of grid numerators over μ.
    simp_rw [hgrid] at hcost
    rw [← Finset.sum_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)] at hcost
    have hh : ∑ k : Fin (2 * P.n + 2), (N (Fin.natAdd P.m k) : ℝ) < (2 : ℝ) ^ b := by
      linarith [show (0 : ℝ) < 2 ^ b by positivity]
    exact_mod_cast hh
  exact P.feasible_of_dyadic F hcap b N hlo hhi hin hcostN

/-- Sound decision from any supported approximate grid result:
negative answers exclude real flows, and positive answers recover
an integral witness directly from its dyadic numerator. -/
-- Sketch: The positive branch uses feasible_of_grid_solution. If a
-- real flow exists, OPT=0, so the approximate objective is ≤1/4,
-- contradicting the negative decision threshold.
theorem grid_solution_decision (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (b : ℕ) (N : Fin (P.m + (2 * P.n + 2)) → ℤ)
    {out : ExitResult (P.reduced F hcap)}
    (hgrid : ∀ e, out.flow e = (N e : ℝ) / 2 ^ b) (hsol : Solved 1 (1 / 4) out) :
    ((P.reduced F hcap).objective out.flow < 1 / 2 → P.Feasible F) ∧
      (1 / 2 ≤ (P.reduced F hcap).objective out.flow → ¬ P.RealFeasible F) := by
  constructor
  · exact P.feasible_of_grid_solution F hcap b N hgrid hsol.1
  · intro hneg hreal
    have hOPT := P.OPT_eq_zero_real F hcap hreal
    have hcost := hsol.2
    rw [hOPT] at hcost
    norm_num at hcost
    linarith

end BlockFlow.MaxFlow.Input
