import BlockFlow.Impl.Finite.OuterSeed
import BlockFlow.Impl.Finite.OuterPublicWidth
import Engine.StopTapeOnline

/-! Physical finite controller cursor. Its exact stage data stays
retained during every refinement. The mathematical invariant and
public price-numerator reserve are both indexed by the current
stage and remaining refinement count. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer

variable (P : Input)

/-- Persistent finite cursor. -/
structure FiniteCursor where
  phase : Phase
  left : ℕ
  point : PointData P.n P.redEdges P.redEdges
  stage : StageData P.redEdges

/-- Continuing action, successful terminal decision, or failure. -/
abbrev FiniteMove := P.FiniteCursor ⊕ Option P.Answer

/-- Initial finite cursor from the single shared seed computation. -/
def finiteFirstPlan (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F H : ℕ) (b : P.Setup) :
    Charged P.FiniteCursor :=
  (P.finiteSeedPlan orig cap F H b).map (fun x => ⟨.penalty 0,169*b.ell,x.1,x.2⟩)

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : ℕ)

/-- Mathematical interpretation of the finite cursor. -/
noncomputable def finiteModel (c : P.FiniteCursor) : IpmState (P.reduced F hcap) :=
  let d := P.thresholdProblem F hF hcap
  c.point.model S (d.schedule.stage c.phase) (d.schedule.gamma c.left)

/-- Live finite states retain numerical correctness, exact stage
controls, and the public persistent-price numerator reserve. -/
def FiniteLive (c : P.FiniteCursor) : Prop :=
  let d := P.thresholdProblem F hF hcap
  ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1 c.phase c.left
    (P.finiteModel F hF hcap S c) ∧
  P.StageRep F hF hcap c.stage c.phase ∧
  c.point.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) c.phase c.left)

/-- Remaining controller rank. -/
noncomputable def finiteRank (c : P.FiniteCursor) : ℕ :=
  (P.thresholdProblem F hF hcap).schedule.rank c.phase c.left

/-- A present terminal output certifies the yes/no answer. -/
def finiteGoal (z : Option P.Answer) : Prop := ∃ f, z=some f ∧ P.AnswerOK F f

/-- Every active rank is positive. -/
-- Sketch: Use the original schedule rank, which includes the exit action.
theorem finiteRank_pos (c : P.FiniteCursor) : 0 < P.finiteRank F hF hcap c :=
  (P.thresholdProblem F hF hcap).schedule.rank_pos ..

/-- The initial finite cursor has the complete live invariant. -/
-- Sketch: Combine exact finite initialization, exact stage data
-- and the zero initial price reserve.
theorem finiteFirst_live (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap)
    (H : ℕ) (hH : 0<H) (b : P.Setup) (hb : Setup.Rep P F b) :
    P.FiniteLive F hF hcap a g (2*H) (P.finiteFirstPlan orig cap F H b).value := by
  let d := P.thresholdProblem F hF hcap
  let q := (P.finiteSeedPlan orig cap F H b).value
  have he : 169*b.ell=d.schedule.refinements := by rw [hb.bits]; rfl
  change P.FiniteLive F hF hcap a g (2*H) ⟨.penalty 0,169*b.ell,q.1,q.2⟩
  rw [he]
  refine ⟨?_,P.finiteSeedPlan_stage F hF hcap orig cap ho hc H b hb,?_⟩
  · change ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1 (.penalty 0)
      d.schedule.refinements (q.1.model (2*H) (d.schedule.stage (.penalty 0))
        (d.schedule.gamma d.schedule.refinements))
    rw [d.schedule.gamma_initial,show q.1=(P.finiteInitialPlan orig cap F H b).value from rfl]
    exact P.finiteInitial_active orig cap ho hc F H hH hF hcap b hb
  · change q.1.PriceBound (priceAllowance d.schedule _ (.penalty 0) d.schedule.refinements)
    rw [priceAllowance_initial]
    exact initialPlan_priceBound P.n P.redEdges H (P.startPlan orig cap F).value b.data.upper

/-- The initial finite rank equals the exact public loop fuel. -/
-- Sketch: The represented bit count is the schedule scale bits.
theorem finiteFirst_rank (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (H : ℕ) (b : P.Setup) (hb : Setup.Rep P F b) :
    P.finiteRank F hF hcap (P.finiteFirstPlan orig cap F H b).value = (loopLimits b.ell).fuel := by
  unfold finiteRank
  change (P.thresholdProblem F hF hcap).schedule.rank (.penalty 0) (169*b.ell) = _
  rw [hb.bits]
  exact (P.thresholdProblem F hF hcap).schedule.rank_initial

end BlockFlow.MaxFlow.Input
