import BlockFlow.Impl.Stage.Controller
import Engine.StopTapeLaw

/-!
# Replay the stage controller on adaptive ticket lists

Only the law of the supplied list observes the current numerical
state. The stage controller itself is a deterministic open method.
-/

namespace BlockFlow.Impl.Stage

open Engine BlockFlow.Spec BlockFlow.Ipm.Driver

variable {V T A : Type} {n m J : ℕ}

variable (l : Limits) (b : Services ℝ T A n m J)

/-- One ticket under exact scalar replies. -/
noncomputable def action (s : Cursor ℝ n m J) (t : T) := evalExact (step l b s t)

-- Sketch: Evaluation commutes with the continuation and with the early return.
theorem eval_stop (ts : List T) (s : Cursor ℝ n m J) :
    evalExact (StopTape.run (step l b) none ts s) =
      StopTape.replay (action l b) none ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [StopTape.run, StopTape.replay, evalExact_bind]
    unfold action
    cases he : evalExact (step l b s t) with
    | inl s' => exact ih s'
    | inr a => rfl

variable (draw : Cursor ℝ n m J → PMF T)

open scoped ENNReal

/-- Observe the actual method on the list of supplied tickets. -/
noncomputable def runLaw (f : Frame ℝ n m J) : PMF (Option A) :=
  (StopTape.tickets (action l b) draw l.fuel (first l f)).map fun ts => evalExact (run l b f ts)

-- Sketch: Every sampled tape fits the cap. On these lists exact
-- replay is the evaluation of the controller.
theorem runLaw_almost (live : Cursor ℝ n m J → Prop) (rank : Cursor ℝ n m J → ℕ)
    (goal : Option A → Prop) {risk : ℝ≥0∞}
    (pos : ∀ s, live s → 0 < rank s)
    (ok : ∀ s, live s → Almost (draw s)
      (fun t => StopTape.progress live rank goal s (action l b s t)) risk)
    (f : Frame ℝ n m J) (hf : live (first l f)) (hr : rank (first l f) ≤ l.fuel) :
    Almost (runLaw l b draw f) goal (l.fuel * risk) := by
  apply Almost.map
  refine (StopTape.replay_almost (action l b) draw live rank goal pos ok none
    l.fuel (first l f) hf hr).monoOn ?_
  intro ts ht h
  rw [run, List.take_of_length_le (StopTape.length_le _ _ _ _ _ ht), eval_stop]
  exact h

end BlockFlow.Impl.Stage
