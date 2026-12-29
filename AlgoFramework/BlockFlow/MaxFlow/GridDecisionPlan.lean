import BlockFlow.MaxFlow.GridAttemptPlan

/-!
# L7: executable grid decision, retry and integral recovery

The weight-free grid attempt yields an exact integer stopping
flag and objective flag. On stopping, a positive objective
test runs G6b on the actual repaired numerator and returns
the integral original-edge vector. A negative test excludes
any real flow of that value. A failed stopping test implies
the existing doubling invariant and cannot occur at the
scheduled cap. The entire represented grid path is charged.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.Curvature BlockFlow.Gen.GridCertificate
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Certificate
open BlockFlow.Gen.ForestRoute

variable (P : Input)

/-- Executable outcome of an exit attempt. The retry outcome
requests the next objective stage. -/
inductive GridReply where
  | retry
  | no
  | yes (flow : Vector ℕ P.m)

/-- Finish an actual exact-grid attempt. An integral witness is
constructed only in the accepted positive branch. -/
def finishGridAttemptPlan (orig : Euler.Input P.n P.m) (b : ℕ)
    (attempt : P.GridAttempt) : Charged P.GridReply :=
  (Charged.pay 2 attempt).thenDo fun a =>
    if a.test.passes then
      if a.test.positive then
        (P.gridIntegralPlan orig b a.cert.flow).thenDo fun f => Charged.pay 1 (.yes f)
      else Charged.pay 1 .no
    else Charged.pay 1 .retry

/-- The complete executable exit attempt with retained exact
grid data. -/
def gridDecisionPlan (orig : Euler.Input P.n P.m) (b : ℕ)
    (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) :
    Charged P.GridReply :=
  (P.gridAttemptPlan data M Q).thenDo (P.finishGridAttemptPlan orig b)

/-- Work of an exit attempt, allowing the integral recovery
branch in its budget. -/
def gridDecisionBudget (b : ℕ) : ℕ :=
  P.gridAttemptBudget + P.gridIntegralBudget b + 3

/-- The charged terminal branching and possible integral
recovery fit the binary-rounding budget plus constant work. -/
-- Sketch: Inspect both flags and charge integral recovery only
-- when both tests pass.
theorem finishGridAttemptPlan_cost (orig : Euler.Input P.n P.m) (b : ℕ)
    (attempt : P.GridAttempt) :
    (P.finishGridAttemptPlan orig b attempt).cost ≤ P.gridIntegralBudget b + 3 := by
  simp only [finishGridAttemptPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value]
  split
  · split
    · simp only [Charged.thenDo_cost, Charged.pay_cost]
      have h := P.gridIntegralPlan_cost orig b attempt.cert.flow
      omega
    · simp
  · simp

/-- The complete attempt including any recovered witness fits
its explicit charged budget. -/
-- Sketch: Compose the attempt and result-branch allowances.
theorem gridDecisionPlan_cost (orig : Euler.Input P.n P.m) (b : ℕ)
    (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) :
    (P.gridDecisionPlan orig b data M Q).cost ≤ P.gridDecisionBudget b := by
  have ha := P.gridAttemptPlan_cost data M Q
  have hf := P.finishGridAttemptPlan_cost orig b (P.gridAttemptPlan data M Q).value
  simp only [gridDecisionPlan, Charged.thenDo_cost, gridDecisionBudget]
  omega

/-- Correctness contract of the executable reply at an active
objective stage. Retry certifies the next stage's full active
invariant; the terminal cases certify the decision. -/
def GridReplyOK (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (k : ℕ) (s : IpmState (P.reduced F hcap)) : P.GridReply → Prop
  | .retry =>
      let d := P.thresholdProblem F hF hcap
      k < d.schedule.doublings ∧
        ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1
          (.objective (k + 1)) d.schedule.refinements
          (enterStage d.schedule (.objective (k + 1)) s.X (fun i => 2 * s.y i))
  | .no => ¬ P.RealFeasible F
  | .yes f => P.IsFlow (vectorFn f) ∧ P.value (vectorFn f) = F

/-- The actual grid decision/retry plan satisfies the corresponding
branch of the L6/L7 correctness contract. -/
-- Sketch: Use the exact certificate's valid outward criterion.
-- On failure, the capped-scale theorem excludes the terminal
-- objective stage and the outward doubling theorem supplies the
-- new active invariant. On acceptance, Solved and the objective
-- test either yield the executable G6b witness or exclude a real
-- feasible flow by the zero-optimum characterization.
theorem gridDecisionPlan_correct (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (orig : Euler.Input P.n P.m) (ho : storedGraph orig = P.G)
    (b : ℕ) (data : P.ExactGridData) (hd : ExactGridData.Rep P F b data)
    (input : GridExitInput s P.decisionScale P.s) (hμ : input.denom = 2 ^ b)
    (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n)
    (hM : vectorFn M = input.blendNum) (hQ : vectorFn Q = input.priceNum) :
    P.GridReplyOK F hF hcap k s (P.gridDecisionPlan orig b data M Q).value := by
  let d := P.thresholdProblem F hF hcap
  let out := input.result (gridSpanningForest data.graph)
  let attempt := (P.gridAttemptPlan data M Q).value
  let upper : ℝ := ((testPlan attempt.cert).value.excess : ℝ) / (attempt.cert.denom : ℝ) ^ 2
  obtain ⟨hrep, hout, hmargin, hgap⟩ :=
    P.gridAttemptPlan_correct F hF hcap hs data hd input hμ M Q hM hQ
  change P.DecisionTestRep F hcap attempt.cert out at hrep
  have htest : OutwardTestOK (costGrad (P.reduced F hcap).totalCost) 1 (1 / 4) out upper :=
    DecisionTestRep.outward_exact P hrep
  have hpass : attempt.test.passes = true ↔ upper ≤ 1 / 4 :=
    DecisionTestRep.passes_iff P hrep
  have hpos : attempt.test.positive = true ↔ (P.reduced F hcap).objective out.flow < 1 / 2 :=
    DecisionTestRep.positive_iff P hrep
  change P.GridReplyOK F hF hcap k s (P.finishGridAttemptPlan orig b attempt).value
  simp only [finishGridAttemptPlan, Charged.thenDo_value, Charged.pay_value]
  split
  next haccept =>
    have hsol := outward_exit_correct (by norm_num : (0 : ℝ) ≤ 1) hout htest
      (hpass.mp haccept)
    split
    next hpositive =>
      change P.IsFlow (vectorFn (P.gridIntegralPlan orig b attempt.cert.flow).value) ∧
        P.value (vectorFn (P.gridIntegralPlan orig b attempt.cert.flow).value) = F
      have hgrid (e : Fin P.redEdges) :
          out.flow e = ((vectorFn attempt.cert.flow e : ℤ) : ℝ) / 2 ^ b := by
        have hh := congrFun hrep.flow e
        change ((vectorFn attempt.cert.flow e : ℤ) : ℝ) / attempt.cert.denom = out.flow e at hh
        have hden : attempt.cert.denom = 2 ^ b := hd.denom
        rw [hden] at hh
        simpa using hh.symm
      exact P.gridIntegralPlan_of_solution orig ho F hcap b attempt.cert.flow hgrid
        hsol.1 (hpos.mp hpositive)
    next hn =>
      change ¬ P.RealFeasible F
      intro hreal
      have hOPT := P.OPT_eq_zero_real F hcap hreal
      have hcost := hsol.2
      rw [hOPT] at hcost
      have hneg : 1 / 2 ≤ (P.reduced F hcap).objective out.flow :=
        le_of_not_gt (fun h => hn (hpos.mpr h))
      change (P.reduced F hcap).objective out.flow ≤ _ at hcost
      linarith
  next hfail =>
    have hfailR : 1 / 4 < upper := lt_of_not_ge (fun h => hfail (hpass.mpr h))
    have hk : k < d.schedule.doublings := by
      by_contra! hn
      have hle : k ≤ d.schedule.doublings := hs.valid
      have he : k = d.schedule.doublings := Nat.le_antisymm hle hn
      have hs' := hs
      rw [he] at hs'
      have hh := outward_progress_at_cap d.bounds hs' hout hgap htest
      exact (not_lt_of_ge hh) hfailR
    change k < d.schedule.doublings ∧
      ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1
        (.objective (k + 1)) d.schedule.refinements
        (enterStage d.schedule (.objective (k + 1)) s.X (fun i => 2 * s.y i))
    exact ⟨hk, outward_double_inv d.bounds d.facts hs hk hout hgap htest hfailR⟩

/-- Complete executable exit/recovery path from represented
original endpoints and capacities, given the two rounded
grid numerator vectors. -/
def gridDecisionFromInputPlan (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (F b : ℕ) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) : Charged P.GridReply :=
  (P.gridDataPlan orig cap F b).thenDo fun data =>
    P.gridDecisionPlan orig b data M Q

/-- Full charged work includes the exact reduced input
construction and the represented exit/recovery path. -/
theorem gridDecisionFromInputPlan_cost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (F b : ℕ) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) :
    (P.gridDecisionFromInputPlan orig cap F b M Q).cost ≤
      P.gridDataBudget b + P.gridDecisionBudget b := by
  exact Nat.add_le_add (P.gridDataPlan_cost orig cap F b)
    (P.gridDecisionPlan_cost orig b (P.gridDataPlan orig cap F b).value M Q)

/-- The complete represented grid-exit/recovery path is linear
in graph size per denominator bit, with an explicit coefficient. -/
-- Sketch: Its exact-data and attempt scans are linear in the
-- reduced graph size plus b. The integral witness recovery
-- adds its linear per-bit allowance, and the reduced size is
-- at most twice the original vertex-plus-edge count plus two.
theorem gridDecisionBudget_linear (b : ℕ) :
    P.gridDataBudget b + P.gridDecisionBudget b ≤ 600 * (b + 1) * (P.n + P.m + 1) := by
  let S := P.n + P.m + 1
  have hS : 1 ≤ S := by unfold S; omega
  have hM : P.redEdges ≤ 2 * S := by unfold redEdges S; omega
  have hbase : P.gridDataBudget b + P.gridAttemptBudget + 3 ≤ 400 * S + 2 * b := by
    unfold gridDataBudget gridAttemptBudget Discovery.workBudget Discovery.tickCharge
      Discovery.ticks redEdges S
    omega
  have hIntegral := P.gridIntegralBudget_linear b
  have hS' : S ≤ (b + 1) * S := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hb' : b ≤ (b + 1) * S := calc
    b ≤ b + 1 := Nat.le_succ _
    _ = (b + 1) * 1 := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ hS
  calc
    P.gridDataBudget b + P.gridDecisionBudget b ≤
        400 * S + 2 * b + 162 * (b + 1) * S := by
      unfold gridDecisionBudget
      change P.gridIntegralBudget b ≤ 162 * (b + 1) * S at hIntegral
      omega
    _ ≤ 400 * ((b + 1) * S) + 2 * ((b + 1) * S) + 162 * (b + 1) * S := by
      exact Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left _ hS') (Nat.mul_le_mul_left _ hb')) _
    _ = 564 * (b + 1) * S := by ring
    _ ≤ 600 * (b + 1) * (P.n + P.m + 1) := by
      exact Nat.mul_le_mul_right S (Nat.mul_le_mul_right (b + 1) (by decide))

/-- Uniform explicit work for every complete represented grid
decision path at the common decision bit count. -/
-- Sketch: Specialize the linear budget to the uniform
-- denominator depth used throughout the threshold search.
theorem gridDecisionFromInputPlan_work (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (F : ℕ) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) :
    (P.gridDecisionFromInputPlan orig cap F (exitGridBits P.decisionScale) M Q).cost ≤
      600 * (exitGridBits P.decisionScale + 1) * (P.n + P.m + 1) :=
  (P.gridDecisionFromInputPlan_cost orig cap F (exitGridBits P.decisionScale) M Q).trans
    (P.gridDecisionBudget_linear (exitGridBits P.decisionScale))

/-- From the represented original input and the two rounded
numerator vectors, the complete charged grid path returns
a certified threshold answer or a certified objective retry. -/
-- Sketch: The exact reduced-data construction has its
-- representation theorem, then apply gridDecisionPlan_correct.
theorem gridDecisionFromInputPlan_correct (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    (b : ℕ) (input : GridExitInput s P.decisionScale P.s) (hμ : input.denom = 2 ^ b)
    (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n)
    (hM : vectorFn M = input.blendNum) (hQ : vectorFn Q = input.priceNum) :
    P.GridReplyOK F hF hcap k s
      (P.gridDecisionFromInputPlan orig cap F b M Q).value :=
  P.gridDecisionPlan_correct F hF hcap hs orig ho b _
    (P.gridDataPlan_correct orig cap ho hc F b) input hμ M Q hM hQ

end BlockFlow.MaxFlow.Input
