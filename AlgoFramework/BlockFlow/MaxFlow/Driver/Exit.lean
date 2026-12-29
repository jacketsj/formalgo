import BlockFlow.MaxFlow.GridRoundDecision
import BlockFlow.Ipm.Driver.ControllerLaw

/-!
# The objective boundary of the represented controller

Convert just the required frame columns to indexed vectors. The outer
option in the test result requests a retry. An accepted answer either
excludes feasibility or supplies an integral original-edge vector.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

abbrev Answer := Option (Vector ℕ P.m)

/-- Postcondition on an accepted answer. -/
def AnswerOK (F : ℕ) : P.Answer → Prop
  | none => ¬ P.RealFeasible F
  | some f => P.IsFlow (vectorFn f) ∧ P.value (vectorFn f) = F

def readReply : P.GridReply → Option P.Answer
  | .retry => none
  | .no => some none
  | .yes f => some (some f)

/-- Only these columns are read by the rounding service. -/
def columns {V : Type} (f : Frame V P.n P.redEdges P.redEdges) :
    Charged (Scalars V P.n P.redEdges) :=
  let (x, y, _, u, _, _) := f.point
  Charged.pay (2 * P.redEdges + P.n + 2)
    ⟨Vector.ofFn x, Vector.ofFn y, Vector.ofFn u, f.params.tau, P.s⟩

variable {V : Type} (orig : Euler.Input P.n P.m) (data : P.ExactGridData) (ell : ℕ)

/-- Actual controller callback on the current numerical state. -/
def checkM (_k : ℕ) (f : Frame V P.n P.redEdges P.redEdges) :
    Method (OpRet V) (Option P.Answer) := do
  let z ← P.roundGridDecisionM orig data ell (P.columns f).value
  pure (P.readReply z.value)

-- Sketch: The wrapper asks no further scalar questions.
theorem checkM_within (k : ℕ) (f : Frame V P.n P.redEdges P.redEdges) (hCost : ℕ) :
    (P.checkM orig data ell k f).Within (opFee hCost) (P.roundGridAskBudget ell) :=
  (P.roundGridDecisionM_within orig data ell (P.columns f).value hCost).bind (m := 0)
    fun _ => Method.within_pure _ _

-- Sketch: The projection is the stored view used by the rounding service.
theorem columns_rep (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (s : IpmState (P.reduced F hcap)) :
    ScalarsRep s P.s (P.columns (view s)).value :=
  Scalars.ofState_rep _ _

-- Sketch: The two accepted cases and the certified doubling case are
-- definitionally the three alternatives of the integer grid contract.
theorem checked_reply (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    {k : ℕ} {s : IpmState (P.reduced F hcap)} (z : P.GridReply)
    (hz : P.GridReplyOK F hF hcap k s z) :
    (P.thresholdProblem F hF hcap).Checked (P.AnswerOK F) k s (P.readReply z) := by
  cases z <;> exact hz

-- Sketch: Exact evaluation converts the linked rounding guarantee
-- to the controller's local test obligation on every live frame.
theorem checkM_correct (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (ho : storedGraph orig = P.G) (hell : ell = scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100 * ell) data)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s) :
    (P.thresholdProblem F hF hcap).Checked (P.AnswerOK F) k s
      (evalExact (P.checkM orig data ell k (view s))) := by
  have he := P.roundGridDecisionM_correct F hF hcap hs orig ho data ell hell hd _
    (P.columns_rep F hcap s)
  rw [link_exact_iff] at he
  rw [checkM, evalExact_bind, evalExact_pure]
  exact P.checked_reply F hF hcap _ he

end BlockFlow.MaxFlow.Input
