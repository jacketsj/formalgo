import BlockFlow.Ipm.Nonlinear.Concrete.Solve

/-! # The stage controller on plain states

A safety check on the candidate flow keeps the gradient query in
the positive orthant even on paths outside the success event.
-/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Driver Loop Gen.Curvature Concrete

variable {I : BlockInstance} (d : Problem I)

noncomputable def stage (p : Phase) (s : IpmState I) : Option (State I) := by
  classical
  let next (p : Phase) (y : I.Row → ℝ) : Option (State I) :=
    some (.active p d.schedule.refinements (enterStage d.schedule p s.X y))
  exact match p with
  | .penalty k =>
    if k < d.schedule.halvings then next (.penalty (k + 1)) s.y
    else next (.objective 0) s.y
  | .objective k =>
    let o := exit s
    if I.StrictlyFeasible o.flow then
      if exitTest I o d.ε d.δ then some (.finished o)
      else next (.objective (k + 1)) (fun r => 2 * s.y r)
    else none

-- Sketch: On reachable objective stages the computed forest exit
-- is balanced and has a uniform positive distance to both bounds.
theorem exit_interior {k} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective k) 0 s) :
    I.StrictlyFeasible (exit s).flow := by
  have h := exit_ok d k s hs.valid hs.stage_eq hs.ipm (final_accuracy d.bounds hs)
  have ht : 0 < exitMargin d.R := by unfold exitMargin exitScale Gen.dyadicScale; positivity
  refine ⟨fun e => ?_, h.1.1.2⟩
  obtain ⟨hl, hu⟩ := h.2 e
  constructor <;> linarith

-- Sketch: Compare the two phase transitions and the same Boolean test.
theorem stage_eq {p} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p 0 s) :
    stage d p s = some (stageEnd d p s hs).val := by
  cases p with
  | penalty k =>
    by_cases hk : k < d.schedule.halvings
    · simp [stage, stageEnd, hk]
    · have he : k = d.schedule.halvings := Nat.le_antisymm hs.valid (Nat.le_of_not_lt hk)
      subst k
      simp [stage, stageEnd]
  | objective k =>
    have h := exit_interior d hs
    by_cases he : exitTest I (exit s) d.ε d.δ = true <;> simp [stage, stageEnd, h, he]

end BlockFlow.Ipm.Nonlinear.Raw
