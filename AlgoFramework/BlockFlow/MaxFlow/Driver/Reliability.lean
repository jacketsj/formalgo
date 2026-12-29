import BlockFlow.MaxFlow.Driver.Threshold

/-!
# From local refinement reliability to integral threshold answers

Each refinement can use its own conditional ticket distribution.
Only active frames need a local guarantee. The exit obligation is
discharged by the actual grid method on the retained integer data.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open scoped ENNReal

variable (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F : ℕ)
    {T : Type} (u : P.Improver ℝ T)
    (draw : P.Setup → Cursor ℝ P.n P.redEdges P.redEdges → PMF T)

/-- The sole missing numerical contract for one threshold. -/
def Improves (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) (risk : ℝ≥0∞) : Prop :=
  let d := P.thresholdProblem F hF hcap
  ∀ a, Setup.Rep P F a →
    ∀ p r s, ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1 p (r + 1) s →
      Almost (draw a ⟨p, r + 1, view s⟩) (fun t =>
        d.Improved s (evalExact (u a p r (view s) t))) risk

-- Sketch: At the objective boundary invoke the verified integral
-- test and use the certified retry case at the next stage.
theorem services_reliable (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (ho : storedGraph orig = P.G) {risk : ℝ≥0∞} (hu : P.Improves F u draw hF hcap risk)
    (a : P.Setup) (ha : Setup.Rep P F a) :
    (P.thresholdProblem F hF hcap).Reliable (P.services orig u a) (draw a) (P.AnswerOK F) risk :=
  ⟨hu a ha, fun _ _ hs =>
    P.checkM_correct orig a.data a.ell F hF hcap ho ha.bits ha.grid hs⟩

/-- Sample the successive execution tickets for this retained setup. -/
noncomputable def setupTickets (a : P.Setup) : PMF (List T) :=
  let l := loopLimits a.ell
  let f := evalExact (P.initialM (V := ℝ) orig cap F a.data)
  StopTape.tickets (action l (P.services orig u a)) (draw a) l.fuel (first l f)

-- Sketch: Erase the scalar initialization before running the method.
-- The ticket generator observes the very same initial frame.
theorem setupLaw_eq (a : P.Setup) :
    (P.setupTickets orig cap F u draw a).map
        (fun ts => evalExact (P.fromSetup orig cap F u a ts)) =
      Stage.runLaw (loopLimits a.ell) (P.services orig u a) (draw a)
        (evalExact (P.initialM orig cap F a.data)) := by
  simp only [fromSetup, evalExact_bind, setupTickets, Stage.runLaw]

-- Sketch: Substitute the computed limits and the exact initialized
-- frame. Invoke the bounded controller theorem on those values.
theorem setup_almost (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {risk : ℝ≥0∞} (hu : P.Improves F u draw hF hcap risk)
    (a : P.Setup) (ha : Setup.Rep P F a) :
    Almost ((P.setupTickets orig cap F u draw a).map
        (fun ts => evalExact (P.fromSetup orig cap F u a ts)))
      (LinearProblem.Accepted (P.AnswerOK F)) ((loopLimits a.ell).fuel * risk) := by
  rw [P.setupLaw_eq, P.limits_eq F a ha hF hcap,
    P.initialM_eq orig cap F a.data hF hcap ho hc ha.grid]
  exact (P.thresholdProblem F hF hcap).controller_almost
    (P.services_reliable orig F u draw hF hcap ho hu a ha)

/-- Distribution of the concrete method's tickets from the stored graph. -/
noncomputable def thresholdTickets : PMF (List T) :=
  P.setupTickets orig cap F u draw (P.setupPlan orig cap F).value

-- Sketch: The setup traversal supplies both representation fields.
theorem thresholdM_almost (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {risk : ℝ≥0∞} (hu : P.Improves F u draw hF hcap risk) :
    Almost ((P.thresholdTickets orig cap F u draw).map
        (fun ts => evalExact (P.thresholdM orig cap F u ts)))
      (LinearProblem.Accepted (P.AnswerOK F))
      ((loopLimits (scaleBits P.decisionScale)).fuel * risk) := by
  have hs := P.setupPlan_rep orig cap F ho hc
  have h := P.setup_almost orig cap F u draw hF hcap ho hc hu _ hs
  rw [hs.bits] at h
  exact h

end BlockFlow.MaxFlow.Input
