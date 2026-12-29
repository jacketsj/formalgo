import BlockFlow.MaxFlow.GridExactDataPlan
import BlockFlow.MaxFlow.GridCertificatePlan
import BlockFlow.Ipm.Driver.GridSpanningPlan

/-!
# L7: an exact executable grid exit attempt

For a fixed decision threshold, the exact reduced graph and
integer grid data may be retained across exit attempts. The
two rounded vectors are the blend and anchored prices. Compute
a spanning-forest repair of the blend and evaluate the exact
integer certificate on that flow numerator and price vector.
The proof combines the weight-free grid exit and the exact
outward stopping-test interpretation.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Certificate BlockFlow.Gen.ForestRoute
open BlockFlow.Gen.GridCertificate

variable (P : Input)

/-- The actual repaired grid data and the integer test result. -/
structure GridAttempt where
  cert : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges
  test : Result

/-- Construct the exact integer certificate input by weight-free
forest discovery and common-denominator repair. -/
def gridCertPlan (data : P.ExactGridData) (M : Vector ℤ P.redEdges)
    (Q : Vector ℤ P.n) : Charged (BlockFlow.Gen.GridCertificate.Input P.n P.redEdges) :=
  (gridSpanningPlan data.graph M data.demand data.lower).thenDo fun N =>
    Charged.pay 1 ⟨data.graph, data.denom, N, Q, data.upper, data.cost⟩

/-- The certificate plan retains the repaired numerator and
all the represented exact input data. -/
-- Sketch: Only the flow vector is changed by the spanning repair.
theorem gridCertPlan_value (data : P.ExactGridData) (M : Vector ℤ P.redEdges)
    (Q : Vector ℤ P.n) :
    (P.gridCertPlan data M Q).value =
      ⟨data.graph, data.denom, (gridSpanningPlan data.graph M data.demand data.lower).value,
        Q, data.upper, data.cost⟩ := rfl

/-- One grid exit attempt, computing the repaired numerator
and exact integer certificate. -/
def gridAttemptPlan (data : P.ExactGridData) (M : Vector ℤ P.redEdges)
    (Q : Vector ℤ P.n) : Charged P.GridAttempt :=
  (P.gridCertPlan data M Q).thenDo fun a =>
    (testPlan a).thenDo fun test => Charged.pay 1 ⟨a, test⟩

/-- The attempt returns the actual certificate data. -/
-- Sketch: Its final record retains the certificate input.
@[simp] theorem gridAttemptPlan_cert (data : P.ExactGridData)
    (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) :
    (P.gridAttemptPlan data M Q).value.cert = (P.gridCertPlan data M Q).value := rfl

/-- The attempt returns the actual exact integer test result. -/
-- Sketch: Its final record contains testPlan's returned flags.
@[simp] theorem gridAttemptPlan_test (data : P.ExactGridData)
    (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) :
    (P.gridAttemptPlan data M Q).value.test =
      (testPlan (P.gridAttemptPlan data M Q).value.cert).value := rfl

/-- Linear work of one grid attempt after the exact reduced
grid data have been materialized. -/
def gridAttemptBudget : ℕ :=
  Discovery.workBudget P.n P.redEdges + 50 * P.redEdges + 12 * P.n + 15

/-- The actual charged attempt pays for discovery, integer
routing, certificate accumulation and both comparisons. -/
-- Sketch: Compose gridSpanningPlan_cost with the fixed
-- certificate-record and test charges.
theorem gridAttemptPlan_cost (data : P.ExactGridData)
    (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) :
    (P.gridAttemptPlan data M Q).cost ≤ P.gridAttemptBudget := by
  have h := gridSpanningPlan_cost data.graph M data.demand data.lower
  simp only [gridAttemptPlan, gridCertPlan, Charged.thenDo_cost, Charged.pay_cost,
    testPlan_cost, gridAttemptBudget]
  omega

/-- The stored demand and lower numerators equal those of any
admissible grid input on the same denominator. -/
-- Sketch: Clear the common positive denominator in the exact
-- demand and lower-bound representation equations.
theorem ExactGridData.Rep.matches_input {F b : ℕ} {data : P.ExactGridData}
    (hd : ExactGridData.Rep P F b data) (hcap : ∀ e, 0 < P.cap e)
    {s : IpmState (P.reduced F hcap)} {R : ℝ} {root : Fin P.n}
    (input : GridExitInput s R root) (hμ : input.denom = 2 ^ b) :
    data.denom = input.denom ∧ vectorFn data.demand = input.demandNum ∧
      vectorFn data.lower = input.lowerNum := by
  have hμ0 : (0 : ℝ) < input.denom := by exact_mod_cast input.denom_pos
  refine ⟨hd.denom.trans hμ.symm, ?_, ?_⟩
  · rw [hd.demand]
    funext v
    have hh := input.demand_eq v
    change (input.demandNum v : ℝ) / input.denom =
      (P.reduced F hcap).demand v - P.redGraph.inflow (fun _ => 0) v at hh
    have hzero : P.redGraph.inflow (fun _ => (0 : ℝ)) v = 0 := by simp [Digraph.inflow]
    rw [P.reduced_demand_int F hcap, hzero, sub_zero] at hh
    have hr := (div_eq_iff hμ0.ne').mp hh
    rw [hμ] at hr
    push_cast at hr
    exact_mod_cast (by simpa [mul_comm] using hr.symm :
      (2 : ℝ) ^ b * (P.demandInt F v : ℝ) = (input.demandNum v : ℝ))
  · rw [hd.lower]
    funext e
    have hh := input.lower_eq e
    change (input.lowerNum e : ℝ) / input.denom = 0 at hh
    have hr := (div_eq_iff hμ0.ne').mp hh
    have h0 : (input.lowerNum e : ℝ) = 0 := by simpa using hr
    exact_mod_cast h0.symm

/-- The actual spanning-forest attempt represents a valid
rounded exit of the reduced problem with the strengthened gap.
Its test is the exact admissible outward estimate. -/
-- Sketch: Match the exact numerator data to the grid provider,
-- apply the spanning-grid plan theorem, and interpret the
-- certificate vector in the reduced singleton linear problem.
theorem gridAttemptPlan_correct (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    {b : ℕ} (data : P.ExactGridData) (hd : ExactGridData.Rep P F b data)
    (input : GridExitInput s P.decisionScale P.s) (hμ : input.denom = 2 ^ b)
    (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n)
    (hM : vectorFn M = input.blendNum) (hQ : vectorFn Q = input.priceNum) :
    let out := input.result (gridSpanningForest data.graph)
    let attempt := (P.gridAttemptPlan data M Q).value
    P.DecisionTestRep F hcap attempt.cert out ∧
      ExitOK (costGrad (P.reduced F hcap).totalCost) (1 / 4) s.st.tau out ∧
      Margin (exitMargin P.decisionScale) out ∧
      (P.reduced F hcap).objective out.flow -
        certificateValue (P.reduced F hcap) (costGrad (P.reduced F hcap).totalCost)
          out.flow out.price ≤ (P.reduced F hcap).nu / s.st.tau + (1 / 4) / 16 := by
  let d := P.thresholdProblem F hF hcap
  let T := gridSpanningForest data.graph
  let out := input.result T
  let a := (P.gridAttemptPlan data M Q).value.cert
  obtain ⟨hden, hD, hL⟩ := ExactGridData.Rep.matches_input P hd hcap input hμ
  obtain ⟨hnum, hout, hmarg, hgap⟩ :=
    d.spanning_grid_plan_correct hs hd.graph input M data.demand data.lower hM hD hL
  have ha : a = ⟨data.graph, data.denom,
      (gridSpanningPlan data.graph M data.demand data.lower).value, Q, data.upper, data.cost⟩ := rfl
  refine ⟨?_, hout, hmarg, hgap⟩
  change P.DecisionTestRep F hcap a out
  constructor
  · rw [ha]
    change 0 < data.denom
    rw [hden]
    exact input.denom_pos
  · rw [ha]
    exact hd.graph
  · rw [ha]
    funext e
    change ((vectorFn (gridSpanningPlan data.graph M data.demand data.lower).value e : ℤ) : ℝ)
      / data.denom = (input.flowNum T e : ℝ) / input.denom
    exact congrArg₂ (fun (u : ℤ) (v : ℕ) => (u : ℝ) / v) (congrFun hnum e) hden
  · rw [ha]
    funext v
    change ((vectorFn Q v : ℤ) : ℝ) / data.denom = _
    rw [hQ, hden]
    rfl
  · rw [ha]
    exact hd.upper
  · rw [ha]
    exact hd.cost

end BlockFlow.MaxFlow.Input
