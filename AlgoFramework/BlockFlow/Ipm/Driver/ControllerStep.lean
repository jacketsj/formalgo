import BlockFlow.Ipm.Driver.Controller

/-!
# One represented transition spends one rank unit

Recover the hidden active point at the current stage. Each deterministic
change advances the actual arrays to the view of the next active point.
The check service may also terminate with a certified answer.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

variable {p : Phase} {r : ℕ} {s : IpmState I}

/-- A controller transition either certifies its output or makes progress. -/
def Progress (goal : A → Prop) (c : Cursor ℝ I.n I.m I.J) :=
  StopTape.progress d.Live d.remaining (Accepted goal) c

-- Sketch: Stage changes preserve activity at the reset countdown and
-- use exactly one remaining action.
theorem change_progress (goal : A → Prop) {q : Phase} {f : Frame ℝ I.n I.m I.J}
    (hn : d.schedule.Next p q)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε q d.schedule.refinements s) :
    d.Progress goal ⟨p, 0, f⟩ (.inl ⟨q, d.limits.rounds, view s⟩) :=
  ⟨⟨s, hs, rfl⟩, Nat.lt_of_succ_le (d.schedule.rank_change hn).le⟩

variable (b : Services ℝ T A I.n I.m I.J) (goal : A → Prop)

-- Sketch: The refinement leaves stage parameters fixed. Substitute
-- the returned point into the represented frame and apply inv_step.
theorem improve_progress (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s)
    (t : T) (h : d.Improved s (evalExact (b.improve p r (view s) t))) :
    d.Progress goal ⟨p, r + 1, view s⟩
      (action d.limits b ⟨p, r + 1, view s⟩ t) := by
  obtain ⟨u, hu, he⟩ := h
  have hi := inv_step d.bounds d.facts (s := .active p (r+1) s) hs (.refine p r s u hu)
  simp only [action, step, evalExact_bind, he, evalExact_pure]
  refine ⟨⟨u, hi, ?_⟩, Nat.lt_of_succ_le (d.schedule.rank_refine p r).le⟩
  simp [view, hu.1]

-- Sketch: If the halving count is exhausted, validity identifies
-- the current index with the exact switch point.
theorem penalty_progress {k : ℕ}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.penalty k) 0 s) (t : T) :
    d.Progress goal ⟨.penalty k, 0, view s⟩
      (action d.limits b ⟨.penalty k, 0, view s⟩ t) := by
  simp only [action, step, penalty]
  split
  · next hk =>
    rw [evalExact_bind, halve_eq hs.stage_eq, evalExact_pure]
    exact d.change_progress goal (.halve k hk)
      (inv_step d.bounds d.facts (s := .active (.penalty k) 0 s) hs (.halve k hk s))
  · next hk =>
    have hle : k ≤ d.schedule.halvings := hs.valid
    have he : k = d.schedule.halvings := Nat.le_antisymm hle (Nat.le_of_not_gt hk)
    subst k
    rw [evalExact_bind, drop_eq hs.stage_eq, evalExact_pure]
    exact d.change_progress goal .drop
      (inv_step d.bounds d.facts (s := .active _ 0 s) hs (.drop s))

-- Sketch: A retry is legal only below the cap. Its certificate supplies
-- precisely the active invariant at the doubled frame.
theorem objective_progress {k : ℕ}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective k) 0 s)
    (h : d.Checked goal k s (evalExact (b.check k (view s)))) (t : T) :
    d.Progress goal ⟨.objective k, 0, view s⟩
      (action d.limits b ⟨.objective k, 0, view s⟩ t) := by
  simp only [action, step, objective, evalExact_bind]
  cases he : evalExact (b.check k (view s)) with
  | none =>
    rw [he] at h
    obtain ⟨hk, hi⟩ := h
    have hl : k < d.limits.doubles := hk
    simp only [if_pos hl, evalExact_bind, double_eq hs.stage_eq, evalExact_pure]
    exact d.change_progress goal (.double k hk) hi
  | some a =>
    rw [he] at h
    exact ⟨a, rfl, h⟩

end BlockFlow.Ipm.Driver.LinearProblem
