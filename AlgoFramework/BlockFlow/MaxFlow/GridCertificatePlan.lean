import BlockFlow.MaxFlow.GridDecisionIntegral
import BlockFlow.Gen.GridCertificate.Correct

/-!
# L7: exact grid stopping test for the reduced max-flow objective

The reduction has lower bound zero, integral upper bounds,
one edge per singleton group and block, coefficient one,
and constant linear costs zero or one. Consequently its
certificate is exactly the linear grid formula implemented
by the integer scan. The real excess itself satisfies
OutwardTestOK with zero error, so both acceptance and
doubling retain the existing L6 guarantees.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver BlockFlow.Ipm.Certificate
open BlockFlow.Gen.GridCertificate Finset

variable (P : Input)

/-- The integral cost vector of the reduction casts to the
constant real decision gradient. -/
-- Sketch: Split original and auxiliary edges.
theorem decisionWeight_int (e : Fin P.redEdges) :
    P.decisionWeight e = (P.redCostInt e : ℝ) := by
  refine Fin.addCases ?_ ?_ e
  · intro i
    simp [decisionWeight, redCostInt]
  · intro i
    simp [decisionWeight, redCostInt]

/-- Exact representation contract for the integer certificate
input and the actual reduced solver's exit flow and price. -/
structure DecisionTestRep (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges)
    (out : ExitResult (P.reduced F hcap)) : Prop where
  denom_pos : 0 < a.denom
  graph : storedGraph a.graph = P.redGraph
  flow : a.realFlow = out.flow
  price : a.realPrice = out.price
  upper : vectorFn a.upper = P.redHi F
  cost : vectorFn a.cost = P.redCostInt

/-- The represented integer gradient is the reduction's real
reduced gradient. -/
-- Sketch: Groups are edge indices, coefficients are one
-- and the gradient is the constant 0/1 decision weight.
theorem DecisionTestRep.gradient_eq {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges}
    {out : ExitResult (P.reduced F hcap)} (h : P.DecisionTestRep F hcap a out)
    (e : Fin P.redEdges) :
    a.realGradient e =
      reducedGrad (P.reduced F hcap) (costGrad (P.reduced F hcap).totalCost)
        out.price out.flow e := by
  rw [Input.realGradient, h.graph, h.price, h.cost, ← P.decisionWeight_int e]
  unfold reducedGrad
  rw [P.reduced_costGrad F hcap]
  change _ = 1 * P.decisionWeight e - _
  rw [one_mul]
  rfl

/-- The real gap sum of the integer certificate is the
mathematical reduction's certificate gap sum. -/
-- Sketch: Substitute the real reduced gradient, represented
-- bounds and flow and the zero lower bound.
theorem DecisionTestRep.gap_eq {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges}
    {out : ExitResult (P.reduced F hcap)} (h : P.DecisionTestRep F hcap a out)
    (e : Fin P.redEdges) :
    a.realGap e = gapTerm (costGrad (P.reduced F hcap).totalCost) out e := by
  rw [Input.realGap, h.gradient_eq, h.flow, h.upper, ← P.reduced_upper_int F hcap e]
  unfold gapTerm
  change max _ _ = max (_ * (out.flow e - 0)) _
  rw [sub_zero]

/-- The integer objective sum represents the exact reduced
objective. -/
-- Sketch: Split original and auxiliary edge sums; the original
-- edge costs vanish and all auxiliary edge costs equal one.
theorem DecisionTestRep.objective_eq {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges}
    {out : ExitResult (P.reduced F hcap)} (h : P.DecisionTestRep F hcap a out) :
    a.realObjective = (P.reduced F hcap).objective out.flow := by
  rw [Input.realObjective, h.cost, h.flow, P.objective_eq, Fin.sum_univ_add]
  simp [redCostInt]

/-- The represented exact excess equals the real stopping-test
expression of the reduction. -/
-- Sketch: The sum of gap maxima is objective minus certificate;
-- the ε=1 test expression is twice this gap minus objective.
theorem DecisionTestRep.excess_eq {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges}
    {out : ExitResult (P.reduced F hcap)} (h : P.DecisionTestRep F hcap a out) :
    a.realExcess = certificateExcess (costGrad (P.reduced F hcap).totalCost) 1 out := by
  have hgap : (∑ e, a.realGap e) =
      (P.reduced F hcap).objective out.flow -
        certificateValue (P.reduced F hcap) (costGrad (P.reduced F hcap).totalCost)
          out.flow out.price := by
    rw [gap_eq_max_sum]
    exact sum_congr rfl fun e _ => DecisionTestRep.gap_eq P h e
  rw [Input.realExcess, hgap, h.objective_eq, certificateExcess]
  ring

/-- The actual exact excess numerator over μ² is the real
certificate excess, and is a valid outward estimate with
zero rounding error. -/
-- Sketch: Clear the denominator in testPlan_excess_cast, then
-- apply the exact model interpretation.
theorem DecisionTestRep.outward_exact {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges}
    {out : ExitResult (P.reduced F hcap)} (h : P.DecisionTestRep F hcap a out) :
    OutwardTestOK (costGrad (P.reduced F hcap).totalCost) 1 (1 / 4) out
      (((testPlan a).value.excess : ℝ) / (a.denom : ℝ) ^ 2) := by
  have hμ : (0 : ℝ) < a.denom := by exact_mod_cast h.denom_pos
  have he : ((testPlan a).value.excess : ℝ) / (a.denom : ℝ) ^ 2 =
      certificateExcess (costGrad (P.reduced F hcap).totalCost) 1 out := by
    rw [testPlan_excess_cast a h.denom_pos, h.excess_eq]
    field_simp
  rw [he]
  exact ⟨le_rfl, by linarith⟩

/-- The accepted flag of the actual integer scan is precisely
the outward stopping inequality at the exact upper estimate. -/
-- Sketch: Combine the integer comparison theorem and the
-- common-denominator excess identity.
theorem DecisionTestRep.passes_iff {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges}
    {out : ExitResult (P.reduced F hcap)} (h : P.DecisionTestRep F hcap a out) :
    (testPlan a).value.passes = true ↔
      ((testPlan a).value.excess : ℝ) / (a.denom : ℝ) ^ 2 ≤ 1 / 4 := by
  have hμ : (0 : ℝ) < a.denom := by exact_mod_cast h.denom_pos
  rw [testPlan_passes_iff a h.denom_pos, testPlan_excess_cast a h.denom_pos,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hμ.ne')]

/-- The actual integer positive flag is the correct strict
reduced-objective test. -/
-- Sketch: Apply testPlan_positive_iff and substitute the
-- real objective interpretation.
theorem DecisionTestRep.positive_iff {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    {a : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges}
    {out : ExitResult (P.reduced F hcap)} (h : P.DecisionTestRep F hcap a out) :
    (testPlan a).value.positive = true ↔ (P.reduced F hcap).objective out.flow < 1 / 2 := by
  rw [testPlan_positive_iff a h.denom_pos, h.objective_eq]

end BlockFlow.MaxFlow.Input
