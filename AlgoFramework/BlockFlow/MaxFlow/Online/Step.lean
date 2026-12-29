import BlockFlow.MaxFlow.Online.Distribution
import Engine.StopTapeOnline

/-!
# Online stage action for a max-flow threshold

A boundary uses the existing deterministic stage procedure. A
refinement computes the static layout, trims the stored point,
requests the numerical inputs and runs one guarded solve.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

variable {V : Type} [Inhabited V] (hCost k : ℕ)
    (orig : Euler.Input P.n P.m) (F : ℕ) (b : P.Setup)

/-- Perform a numerical improvement, requesting a fresh hierarchy
on the currently trimmed capacities. -/
def onlineImprove (left : ℕ) (f : Frame V P.n P.redEdges P.redEdges) :
    Method (Reply V) (Option (IpmPoint V P.n P.redEdges P.redEdges)) := do
  let d ← (P.staticM b).link scalar
  refineM (P.staticContext d) f hCost (P.dispatchFee k b.ell) b.ell left

/-- The only dynamic question is asked inside a live improvement. -/
def onlineStep (s : Cursor V P.n P.redEdges P.redEdges) :
    Method (Reply V) (MoveOut V P.Answer P.n P.redEdges P.redEdges) := do
  match s.left with
  | 0 => (Stage.step (loopLimits b.ell) (P.services orig (capped hCost k P F) b) s none).link scalar
  | r + 1 =>
    match ← P.onlineImprove hCost k b (r + 1) s.frame with
    | none => pure (.inr none)
    | some pt => pure (.inl ⟨s.phase, r, {s.frame with point := pt}⟩)

variable (draw : Request ℝ → PMF (Option (Ticket ℝ)))

-- Sketch: The static layout is deterministic. Apply the conditional
-- law at its exact value, before branching on any service reply.
theorem onlineImprove_law (p : Phase) (r : ℕ) (f : Frame ℝ P.n P.redEdges P.redEdges) :
    (P.onlineImprove hCost k b (r + 1) f).interpret (provide draw) =
      (P.onlineDraw draw F b ⟨p, r + 1, f⟩).map fun t =>
        evalExact (capped hCost k P F b p r f t) := by
  simp only [onlineImprove, Method.interpret_bind, scalar_law, onlineDraw,
    Nat.succ_ne_zero, if_false, capped, evalExact_bind]
  simp only [bind, PMF.pure_bind]
  exact refineM_law _ _ _ _ _ _ _

-- Sketch: At a boundary there is no draw. At a refinement both
-- failure and the next state are deterministic functions of the reply.
theorem onlineStep_law (s : Cursor ℝ P.n P.redEdges P.redEdges) :
    (P.onlineStep hCost k orig F b s).interpret (provide draw) =
      (P.onlineDraw draw F b s).map
        (action (loopLimits b.ell) (P.services orig (capped hCost k P F) b) s) := by
  rcases s with ⟨p, _ | r, f⟩
  · simp only [onlineStep, scalar_law, onlineDraw, if_true, PMF.map, PMF.pure_bind]
    rfl
  · simp only [onlineStep, Method.interpret_bind, P.onlineImprove_law hCost k F b draw p]
    simp only [bind, PMF.bind_map]
    rw [PMF.map]
    congr 1
    funext t
    simp only [Function.comp_apply, action, Stage.step, services, evalExact_bind]
    cases evalExact (capped hCost k P F b p r f t) <;> rfl

end BlockFlow.MaxFlow.Input
