import BlockFlow.Ipm.Nonlinear.Tape.Installed.Refinement
import BlockFlow.Ipm.Nonlinear.Raw.Run

/-! # Adaptive raw controller with a supplied binary cut source

All numerical choices and stage checks use the original Raw
definitions. Refinements now draw their actual bit methods on
the same channel, and a failed call absorbs the remaining
controller actions.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (src : CutSource d a)

noncomputable def stepM : State I → Method Ret (Option (State I))
  | .finished out => pure (some (.finished out))
  | .active p 0 s => pure (Raw.stage d p s)
  | .active p (r+1) s => Option.map (.active p r) <$> refineM src s

noncomputable def stepLaw : State I → PMF (Option (State I))
  | .finished out => PMF.pure (some (.finished out))
  | .active p 0 s => PMF.pure (Raw.stage d p s)
  | .active p (r+1) s => (refineLaw src s).map (Option.map (.active p r))

theorem stepM_law (s : State I) : (stepM src s).interpret fair = stepLaw src s := by
  cases s with
  | finished => rfl
  | active p r s =>
    cases r with
    | zero => rfl
    | succ r => rw [stepM,Method.interpret_pmf_map,refineM_law,stepLaw]

theorem stepM_within (s : State I) : (stepM src s).Within (fun _ => 1) (refinementBudget src) := by
  cases s with
  | finished => exact Method.within_pure _ _
  | active p r s =>
    cases r with
    | zero => exact Method.within_pure _ _
    | succ r => exact (refineM_within src s).map _

noncomputable def runM : ℕ → State I → Method Ret (Option (State I))
  | 0, s => pure (some s)
  | n+1, s => do
    match ← stepM src s with
    | none => pure none
    | some z => runM n z

noncomputable def runLaw : ℕ → State I → PMF (Option (State I))
  | 0,s => PMF.pure (some s)
  | n+1,s => (stepLaw src s).bind (Covers.resume (runLaw n))

theorem runM_law (n : ℕ) (s : State I) : (runM src n s).interpret fair = runLaw src n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runM,Method.interpret_bind,stepM_law,runLaw]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some z => exact ih z

theorem runM_within (n : ℕ) (s : State I) :
    (runM src n s).Within (fun _ => 1) (n * refinementBudget src) := by
  induction n generalizing s with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [runM]
    refine ((stepM_within src s).bind (m := n * refinementBudget src) fun o => ?_).mono ?_
    · cases o with
      | none => exact Method.within_pure _ _
      | some z => exact ih z
    · rw [Nat.succ_mul]
      omega

-- Sketch: A successful reference state has the same stage
-- transition, or the guarded refinement covers it by fits_good.
theorem covers_step (s : Work.Live d) :
    Covers Subtype.val (advance d.bounds d.facts (referenceActions src) s) (stepLaw src s.val) := by
  rcases s with ⟨s,hs⟩
  cases s with
  | finished out => exact Covers.pure Subtype.val (⟨.finished out,hs⟩ : Work.Live d)
  | active p r s =>
    cases r with
    | zero =>
      rw [stepLaw, Raw.stage_eq d hs]
      exact Covers.pure Subtype.val ⟨_, inv_step d.bounds d.facts hs
        ((referenceActions src).stageEnd p s hs).property⟩
    | succ r =>
      let lift : {t // RefineOK (costGrad I.totalCost) d.ε s t} → Work.Live d :=
        fun t => ⟨.active p r t.val, inv_step d.bounds d.facts hs (.refine p r s t.val t.property)⟩
      have he :
          advance d.bounds d.facts (referenceActions src) ⟨.active p (r+1) s,hs⟩ =
          ((referenceActions src).refine p r s hs).map (Option.map lift) := by
        rw [advance]
        congr 1
        funext o
        cases o <;> rfl
      rw [he]
      intro T
      exact Covers.map (covers_refine src hs) lift (.active p r) (g := Subtype.val)
        (fun _ => rfl)

theorem covers_run (n : ℕ) (s : Work.Live d) :
    Covers Subtype.val (runActions d.bounds d.facts (referenceActions src) n s) (runLaw src n s.val) := by
  induction n generalizing s with
  | zero => exact Covers.pure Subtype.val s
  | succ n ih =>
    have he : runActions d.bounds d.facts (referenceActions src) (n+1) s =
        (advance d.bounds d.facts (referenceActions src) s).bind
          (Covers.resume (runActions d.bounds d.facts (referenceActions src) n)) := by
      rw [runActions]
      congr 1
      funext o
      cases o <;> rfl
    rw [he,runLaw]
    intro T
    exact Covers.bind (covers_step src s) (r := runLaw src n) ih

end BlockFlow.Ipm.Nonlinear.Tape.Installed
