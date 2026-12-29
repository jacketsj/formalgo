import BlockFlow.MaxFlow.GridRoundSettings
import BlockFlow.MaxFlow.GridDecisionPlan
import BlockFlow.Spec.ExactFee

/-!
# L7: D12 rounded exit and exact integral decision

At a fixed threshold retain the exact reduced integer/grid
data. The represented opaque active scalar tables supply all
blend and anchor-relative price values through OpRet. Their
two common-grid numerator vectors are computed by the
bounded floor methods, then the charged integer spanning
repair and exact certificate test run on those vectors.
A positive accepted attempt is rounded integrally by G6b.
Every scalar reply path has a uniform request allowance and
a separate meter for the exact integer/storage work.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.Curvature
open BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen.GridCertificate

variable (P : Input)

/-- One D12 rounded exit attempt, retaining the actual grid
numerator and exact test flags. -/
def roundGridAttemptM {V : Type} (data : P.ExactGridData) (ell : ℕ)
    (scalars : Scalars V P.n P.redEdges) : Method (OpRet V) (Charged P.GridAttempt) := do
  let settings := settingsPlan ell
  let words ← roundVectorsM settings.value data.upper scalars
  let attempt := P.gridAttemptPlan data words.value.blend words.value.price
  pure (settings.thenDo fun _ => words.thenDo fun _ => attempt)

/-- Actual D12 rounded-grid decision/retry service on represented
active scalar tables and retained exact reduced integer data. -/
def roundGridDecisionM {V : Type} (orig : Euler.Input P.n P.m)
    (data : P.ExactGridData) (ell : ℕ) (scalars : Scalars V P.n P.redEdges) :
    Method (OpRet V) (Charged P.GridReply) := do
  let attempt ← P.roundGridAttemptM data ell scalars
  pure (attempt.thenDo (P.finishGridAttemptPlan orig (100 * ell)))

/-- Uniform opaque-scalar request count per grid attempt. -/
def roundGridAskBudget (ell : ℕ) : ℕ :=
  P.redEdges * (4 + 2 * (149 * ell + 1)) + P.n * (2 + 2 * (149 * ell + 1))

/-- Uniform recorded integer/storage work for the rounded grid
attempt, before the optional integral witness recovery. -/
def roundGridAttemptBudget (ell : ℕ) : ℕ :=
  498 * ell + 6 + ((8 * (149 * ell + 1) + 7) * (P.redEdges + P.n) + 1) +
    P.gridAttemptBudget

/-- The full rounded path, including the optional integral
witness recovery, has this exact integer/storage allowance. -/
def roundGridDecisionBudget (ell : ℕ) : ℕ :=
  P.roundGridAttemptBudget ell + P.gridIntegralBudget (100 * ell) + 3

/-- Every possible scalar reply path through the rounded attempt
is within the fixed uniform request allowance. -/
-- Sketch: Only the rounded-vector method asks scalar questions;
-- settings and subsequent grid work are charged exact plans.
theorem roundGridAttemptM_within {V : Type} (data : P.ExactGridData) (ell : ℕ)
    (scalars : Scalars V P.n P.redEdges) (hCost : ℕ) :
    (P.roundGridAttemptM data ell scalars).Within (opFee hCost) (P.roundGridAskBudget ell) := by
  have h := roundVectorsM_within (settingsPlan ell).value data.upper scalars hCost
  rw [settingsPlan_steps] at h
  exact h.bind (m := 0) (fun _ => Method.within_pure _ _)

/-- Every reply path through the full rounded decision has the
same opaque-scalar allowance. -/
-- Sketch: The actual integral recovery uses only exact integers.
theorem roundGridDecisionM_within {V : Type} (orig : Euler.Input P.n P.m)
    (data : P.ExactGridData) (ell : ℕ) (scalars : Scalars V P.n P.redEdges) (hCost : ℕ) :
    (P.roundGridDecisionM orig data ell scalars).Within (opFee hCost)
      (P.roundGridAskBudget ell) :=
  (P.roundGridAttemptM_within data ell scalars hCost).bind (m := 0)
    (fun _ => Method.within_pure _ _)

/-- Linking the opaque method to the exact scalar service preserves
the same request budget. -/
-- Sketch: Use the exact service's per-operation fee identity.
theorem roundGridDecisionM_link_within (orig : Euler.Input P.n P.m)
    (data : P.ExactGridData) (ell : ℕ) (scalars : Scalars ℝ P.n P.redEdges) (hCost : ℕ) :
    ((P.roundGridDecisionM orig data ell scalars).link exact).Within (opFee hCost)
      (P.roundGridAskBudget ell) :=
  link_exact_within (P.roundGridDecisionM_within orig data ell scalars hCost)

/-- Every possible reply path records integer/storage work at most
the uniform attempt allowance. -/
-- Sketch: Combine the charged settings, rounded-vector meter and
-- unconditional exact grid attempt work.
theorem roundGridAttemptM_work {V : Type} (data : P.ExactGridData) (ell : ℕ)
    (scalars : Scalars V P.n P.redEdges) :
    (P.roundGridAttemptM data ell scalars).Ensures
      (fun z => z.cost ≤ P.roundGridAttemptBudget ell) := by
  have h := roundVectorsM_work (settingsPlan ell).value data.upper scalars
  simp only [roundGridAttemptM, Method.ensures_bind, Method.ensures_pure]
  refine h.weaken ?_
  intro words hw
  have ha := P.gridAttemptPlan_cost data words.value.blend words.value.price
  rw [settingsPlan_steps] at hw
  simp only [Charged.thenDo_cost, settingsPlan_cost, roundGridAttemptBudget]
  omega

/-- Every possible reply path of the full rounded decision records
integer/storage work within the common budget. -/
-- Sketch: The optional integral recovery is bounded uniformly
-- for every returned integer vector, even on inexact scalar replies.
theorem roundGridDecisionM_work {V : Type} (orig : Euler.Input P.n P.m)
    (data : P.ExactGridData) (ell : ℕ) (scalars : Scalars V P.n P.redEdges) :
    (P.roundGridDecisionM orig data ell scalars).Ensures
      (fun z => z.cost ≤ P.roundGridDecisionBudget ell) := by
  simp only [roundGridDecisionM, Method.ensures_bind, Method.ensures_pure]
  refine (P.roundGridAttemptM_work data ell scalars).weaken ?_
  intro a ha
  have hf := P.finishGridAttemptPlan_cost orig (100 * ell) a.value
  simp only [Charged.thenDo_cost, roundGridDecisionBudget]
  omega

/-- Exact evaluation of the rounded attempt returns the actual
integer attempt on the computed two grid numerator vectors. -/
-- Sketch: Only roundVectorsM performs scalar requests; all
-- remaining charged operations are pure exact integer plans.
theorem roundGridAttemptM_eval (data : P.ExactGridData) (ell : ℕ)
    (scalars : Scalars ℝ P.n P.redEdges) :
    let words := (evalExact (roundVectorsM (settingsPlan ell).value data.upper scalars)).value
    (evalExact (P.roundGridAttemptM data ell scalars)).value =
      (P.gridAttemptPlan data words.blend words.price).value := by
  simp only [roundGridAttemptM, evalExact_bind, evalExact_pure, Charged.thenDo_value]

/-- Exact evaluation of the full rounded path returns the actual
represented grid decision using the two computed vectors. -/
-- Sketch: Use the charged rounded attempt equality and then
-- its exact finishing plan.
theorem roundGridDecisionM_eval (orig : Euler.Input P.n P.m)
    (data : P.ExactGridData) (ell : ℕ) (scalars : Scalars ℝ P.n P.redEdges) :
    let words := (evalExact (roundVectorsM (settingsPlan ell).value data.upper scalars)).value
    (evalExact (P.roundGridDecisionM orig data ell scalars)).value =
      (P.gridDecisionPlan orig (100 * ell) data words.blend words.price).value := by
  simp only [roundGridDecisionM, evalExact_bind, evalExact_pure, Charged.thenDo_value,
    P.roundGridAttemptM_eval, gridDecisionPlan]

/-- The actual D12 rounded scalar outputs are exactly the blend
and price numerators of the chosen decision grid provider. -/
-- Sketch: The represented integral upper vector is precisely
-- the zero-lower reduction's capacity. Apply the active-state
-- range theorem and the exact floor evaluation at the public scale.
theorem roundGridWords_eval (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (data : P.ExactGridData) (ell : ℕ) (hell : ell = scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100 * ell) data)
    (scalars : Scalars ℝ P.n P.redEdges) (ha : ScalarsRep s P.s scalars) :
    let words := (evalExact (roundVectorsM (settingsPlan ell).value data.upper scalars)).value
    vectorFn words.blend = (P.decisionGridInput F hcap s).blendNum ∧
      vectorFn words.price = (P.decisionGridInput F hcap s).priceNum := by
  let d := P.thresholdProblem F hF hcap
  have hU (e : Fin P.redEdges) :
      ((vectorFn data.upper e : ℤ) : ℝ) = (P.reduced F hcap).cap e := by
    have hh := congrFun hd.upper e
    rw [hh]
    change (P.redHi F e : ℝ) = (P.reduced F hcap).upper e - 0
    rw [sub_zero, P.reduced_upper_int F hcap]
  have hden : (settingsPlan ell).value.denom = 2 ^ exitGridBits d.R := by
    change _ = 2 ^ exitGridBits P.decisionScale
    rw [hell, settingsPlan_denom]
  have hrad : (settingsPlan ell).value.radius = 2 ^ (149 * scaleBits d.R) := by
    change _ = 2 ^ (149 * scaleBits P.decisionScale)
    rw [hell, settingsPlan_radius]
  exact LinearProblem.roundVectors_active_eval d hs scalars ha data.upper hU
    (settingsPlan ell).value (settingsPlan_valid ell) hden hrad

/-- The actual D12 rounded exit attempt returns a represented valid
grid exit and its exact stopping test. -/
-- Sketch: Match the two scalar-rounding outputs to the grid provider,
-- then apply the executable spanning repair and integer certificate
-- interpretation.
theorem roundGridAttemptM_correct (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (data : P.ExactGridData) (ell : ℕ) (hell : ell = scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100 * ell) data)
    (scalars : Scalars ℝ P.n P.redEdges) (ha : ScalarsRep s P.s scalars) :
    let out := (P.decisionGridInput F hcap s).result (gridSpanningForest data.graph)
    let attempt := (evalExact (P.roundGridAttemptM data ell scalars)).value
    P.DecisionTestRep F hcap attempt.cert out ∧
      attempt.test = (testPlan attempt.cert).value ∧
      ExitOK (costGrad (P.reduced F hcap).totalCost) (1 / 4) s.st.tau out ∧
      Margin (exitMargin P.decisionScale) out ∧
      (P.reduced F hcap).objective out.flow -
        certificateValue (P.reduced F hcap) (costGrad (P.reduced F hcap).totalCost)
          out.flow out.price ≤ (P.reduced F hcap).nu / s.st.tau + (1 / 4) / 16 := by
  let input := P.decisionGridInput F hcap s
  let words := (evalExact (roundVectorsM (settingsPlan ell).value data.upper scalars)).value
  obtain ⟨hM, hQ⟩ := P.roundGridWords_eval F hF hcap hs data ell hell hd scalars ha
  have hμ : input.denom = 2 ^ (100 * ell) := by
    rw [hell]
    rfl
  obtain ⟨hr, hout, hmarg, hgap⟩ :=
    P.gridAttemptPlan_correct F hF hcap hs data hd input hμ words.blend words.price hM hQ
  have he := P.roundGridAttemptM_eval data ell scalars
  change (evalExact (P.roundGridAttemptM data ell scalars)).value =
    (P.gridAttemptPlan data words.blend words.price).value at he
  simp only [he]
  exact ⟨hr, rfl, hout, hmarg, hgap⟩

/-- Every exact-service reply path of the actual D12 grid
decision/retry method returns the certified branch matching
the active state. -/
-- Sketch: The evaluated scalar method supplies precisely
-- the chosen grid's two numerator vectors, and the charged
-- integer decision plan satisfies GridReplyOK.
theorem roundGridDecisionM_correct (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s)
    (orig : Euler.Input P.n P.m) (ho : storedGraph orig = P.G)
    (data : P.ExactGridData) (ell : ℕ) (hell : ell = scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100 * ell) data)
    (scalars : Scalars ℝ P.n P.redEdges) (ha : ScalarsRep s P.s scalars) :
    ((P.roundGridDecisionM orig data ell scalars).link exact).Ensures
      (fun z => P.GridReplyOK F hF hcap k s z.value) := by
  rw [link_exact_iff]
  let input := P.decisionGridInput F hcap s
  let words := (evalExact (roundVectorsM (settingsPlan ell).value data.upper scalars)).value
  obtain ⟨hM, hQ⟩ := P.roundGridWords_eval F hF hcap hs data ell hell hd scalars ha
  have hμ : input.denom = 2 ^ (100 * ell) := by rw [hell]; rfl
  have he := P.roundGridDecisionM_eval orig data ell scalars
  change (evalExact (P.roundGridDecisionM orig data ell scalars)).value =
    (P.gridDecisionPlan orig (100 * ell) data words.blend words.price).value at he
  rw [he]
  exact P.gridDecisionPlan_correct F hF hcap hs orig ho (100 * ell) data hd
    input hμ words.blend words.price hM hQ

end BlockFlow.MaxFlow.Input
