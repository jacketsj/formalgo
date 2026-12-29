import BlockFlow.Impl.Stage.Schedule
import BlockFlow.Impl.Stage.Replay
import BlockFlow.Ipm.Driver.LinearProblem

/-!
# Contracts for the represented linear driver

The hidden state justifies the current arrays, phase and countdown.
The controller never reads a proof or an exact optimum. The exit
contract permits a direct decision, so it covers integer grid tests.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

/-- Public loop counts in the controller format. -/
noncomputable def limits : Limits :=
  ⟨d.schedule.halvings, d.schedule.doublings, d.schedule.refinements⟩

/-- Initial mutable data. -/
noncomputable def initial := view (startPoint d.schedule (liftStart I d.f0))

/-- A cursor is justified by some active point of the mathematical loop. -/
def Live (c : Cursor ℝ I.n I.m I.J) : Prop :=
  ∃ s, ActiveInv d.schedule (costGrad I.totalCost) d.ε c.phase c.left s ∧ c.frame = view s

/-- Duration measure for the controller. -/
noncomputable def remaining (c : Cursor ℝ I.n I.m I.J) :=
  d.schedule.rank c.phase c.left

/-- A successful refinement returns precisely the updated six arrays. -/
def Improved (s : IpmState I) (o : Option (IpmPoint ℝ I.n I.m I.J)) : Prop :=
  ∃ t, RefineOK (costGrad I.totalCost) d.ε s t ∧ o = some (Layout.point I t.X t.y)

/-- A negative stopping test must justify the next doubled stage.
An accepted decision may carry an integral witness. -/
def Checked (goal : A → Prop) (k : ℕ) (s : IpmState I) : Option A → Prop
  | some a => goal a
  | none => k < d.schedule.doublings ∧
      ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective (k + 1))
        d.schedule.refinements
        (enterStage d.schedule (.objective (k + 1)) s.X (fun i => 2 * s.y i))

/-- Local obligations only at reachable numerical points. -/
structure Reliable (b : Services ℝ T A I.n I.m I.J)
    (draw : Cursor ℝ I.n I.m I.J → PMF T) (goal : A → Prop) (risk : ℝ≥0∞) : Prop where
  improve : ∀ p r s, ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s →
    Almost (draw ⟨p, r + 1, view s⟩)
      (fun t => d.Improved s (evalExact (b.improve p r (view s) t))) risk
  check : ∀ k s, ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective k) 0 s →
    d.Checked goal k s (evalExact (b.check k (view s)))

/-- The driver must return a successful answer. -/
def Accepted (goal : A → Prop) (o : Option A) := ∃ a, o = some a ∧ goal a

-- Sketch: The initial view contains the positive feasible lift and zero prices.
theorem initial_live : d.Live (first d.limits d.initial) :=
  ⟨startPoint d.schedule (liftStart I d.f0), initial_inv d.bounds d.facts, rfl⟩

-- Sketch: The product cap is exactly the initial schedule rank.
theorem initial_remaining : d.remaining (first d.limits d.initial) = d.limits.fuel :=
  d.schedule.rank_initial

-- Sketch: Even the last stage has one remaining exit action.
theorem remaining_pos (c : Cursor ℝ I.n I.m I.J) : 0 < d.remaining c :=
  d.schedule.rank_pos _ _

end BlockFlow.Ipm.Driver.LinearProblem
