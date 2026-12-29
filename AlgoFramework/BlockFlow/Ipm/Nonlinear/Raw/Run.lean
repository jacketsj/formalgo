import BlockFlow.Ipm.Nonlinear.Raw.Refinement
import BlockFlow.Ipm.Nonlinear.Raw.Stage
import BlockFlow.Ipm.Nonlinear.Work.History

/-! # The unfiltered controller and its comparison with the analysis -/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Driver Loop Gen.Curvature Engine

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable def step : State I → PMF (Option (State I))
  | .finished out => PMF.pure (some (.finished out))
  | .active p 0 s => PMF.pure (stage d p s)
  | .active p (r + 1) s => (refine d a s).map (Option.map (.active p r))

-- Sketch: A finished state is absorbing. At stage end the safety
-- check succeeds. Within a stage use the raw refinement comparison.
theorem covers_step (s : Work.Live d) :
    Covers Subtype.val (advance d.bounds d.facts (Work.actions d a) s) (step d a s.val) := by
  rcases s with ⟨s, hs⟩
  cases s with
  | finished out => exact Covers.pure Subtype.val (⟨.finished out,hs⟩ : Work.Live d)
  | active p r s =>
    cases r with
    | zero =>
      rw [step, stage_eq d hs]
      exact Covers.pure Subtype.val ⟨_, inv_step d.bounds d.facts hs
        ((Work.actions d a).stageEnd p s hs).property⟩
    | succ r =>
      let lift : {t // RefineOK (costGrad I.totalCost) d.ε s t} → Work.Live d :=
        fun t => ⟨.active p r t.val, inv_step d.bounds d.facts hs (.refine p r s t.val t.property)⟩
      have he :
          advance d.bounds d.facts (Work.actions d a) ⟨.active p (r+1) s,hs⟩ =
          ((Work.actions d a).refine p r s hs).map (Option.map lift) := by
        rw [advance]
        congr 1
        funext o
        cases o <;> rfl
      rw [he]
      intro T
      exact Covers.map (covers_refine d a hs) lift (.active p r) (g := Subtype.val) (fun _ => rfl)

noncomputable def run : ℕ → State I → PMF (Option (State I))
  | 0, s => PMF.pure (some s)
  | n + 1, s => (step d a s).bind (Covers.resume (run n))

theorem covers_run (n : ℕ) (s : Work.Live d) :
    Covers Subtype.val (runActions d.bounds d.facts (Work.actions d a) n s) (run d a n s.val) := by
  induction n generalizing s with
  | zero => exact Covers.pure Subtype.val s
  | succ n ih =>
    have he : runActions d.bounds d.facts (Work.actions d a) (n+1) s =
        (advance d.bounds d.facts (Work.actions d a) s).bind
          (Covers.resume (runActions d.bounds d.facts (Work.actions d a) n)) := by
      rw [runActions]
      congr 1
      funext o
      cases o <;> rfl
    rw [he, run]
    intro T
    exact Covers.bind (covers_step d a s) (r := run d a n) ih

end BlockFlow.Ipm.Nonlinear.Raw
