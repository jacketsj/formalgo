import BlockFlow.Ipm.Driver.ControllerStep
import BlockFlow.Impl.Stage.Fees

/-!
# Success and price of the represented controller

A refinement is the only action requiring a probabilistic guarantee.
The final check may return any type of certified answer. A retry
always advances the objective phase, so the public cap is sufficient.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

variable {b : Services ℝ T A I.n I.m I.J} {goal : A → Prop}
    {draw : Cursor ℝ I.n I.m I.J → PMF T} {risk : ℝ≥0∞}

-- Sketch: Every ticket works for a deterministic boundary.
private theorem sure {μ : PMF T} {P : T → Prop} (h : ∀ t, P t) : Almost μ P risk := by
  have he : {t | ¬ P t} = (∅ : Set T) := by ext t; simp [h]
  unfold Almost
  rw [he]
  simp

-- Sketch: Recover a state witness. At positive countdown, apply the
-- conditional improvement bound. Both boundary cases are deterministic.
theorem action_almost (hb : d.Reliable b draw goal risk) (c : Cursor ℝ I.n I.m I.J)
    (hc : d.Live c) :
    Almost (draw c) (fun t => d.Progress goal c (action d.limits b c t)) risk := by
  rcases c with ⟨p, r, f⟩
  obtain ⟨s, hs, hf⟩ := hc
  change f = view s at hf
  subst f
  cases r with
  | succ r =>
    exact (hb.improve p r s hs).monoOn (fun t _ => d.improve_progress b goal hs t)
  | zero =>
    cases p with
    | penalty k => exact sure (d.penalty_progress b goal hs)
    | objective k => exact sure (d.objective_progress b goal hs (hb.check k s hs))

-- Sketch: The live invariant and remaining rank discharge the
-- adaptive stopping lemma from the first numerical frame.
theorem controller_almost (hb : d.Reliable b draw goal risk) :
    Almost (Stage.runLaw d.limits b draw d.initial) (Accepted goal) (d.limits.fuel * risk) :=
  Stage.runLaw_almost _ _ _ d.Live d.remaining _ (fun c _ => d.remaining_pos c)
    (d.action_almost hb) _ d.initial_live d.initial_remaining.le

-- Sketch: Every supplied list, including excessively long lists,
-- is processed within the public product cap.
theorem controller_within {hCost refine test : ℕ}
    (hf : Fees b hCost refine test) (ts : List T) :
    (Stage.run d.limits b d.initial ts).Within (opFee hCost)
      (d.limits.fuel * stepFee I.n I.m I.J refine test) :=
  run_within _ hf _ _

end BlockFlow.Ipm.Driver.LinearProblem
