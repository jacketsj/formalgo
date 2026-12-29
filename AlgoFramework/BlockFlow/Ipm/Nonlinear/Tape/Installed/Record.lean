import BlockFlow.Ipm.Nonlinear.Tape.Installed.Solve
import BlockFlow.Ipm.Nonlinear.Raw.Record

/-! # Numerical work log for a binary cut source

The log includes every funded numerical job on the actual law,
including trials that return no solution or arise from poor cuts.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine Driver Loop Raw Gen.BinaryReplay

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (src : CutSource d a)

private noncomputable def fundedSlot (s : IpmState I) (h : Ready d s) (cs : Cuts I) :
    Option (Job d a) := by
  classical
  exact if hk : Funded d a h cs then some ⟨s,h,cs,hk.1⟩ else none

noncomputable def emitRefine (s : IpmState I) :
    PMF (Option (Job d a) × Option (IpmState I)) := by
  classical
  exact if h : Ready d s then
    ((src.draw (point d s).X h.range).interpret fair).bind fun cs =>
      (fundedTrial d a h cs).map (fun z => (fundedSlot (a := a) s h cs, z))
    else PMF.pure (none, none)

theorem erase_refine (s : IpmState I) :
    (emitRefine src s).map Prod.snd = refineLaw src s := by
  unfold emitRefine refineLaw
  split
  · rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext cs
    rw [PMF.map_comp]
    exact PMF.map_id _
  · exact PMF.pure_map _ _

noncomputable def emit : State I → PMF (Option (Job d a) × Option (State I))
  | .active p (r + 1) s =>
    (emitRefine src s).map fun z => (z.1, z.2.map (.active p r))
  | .finished out => (stepLaw src (.finished out)).map fun z => (none,z)
  | .active p 0 s => (stepLaw src (.active p 0 s)).map fun z => (none,z)

theorem erase_step (s : State I) : (emit src s).map Prod.snd = stepLaw src s := by
  cases s with
  | finished => rw [emit, PMF.map_comp]; exact PMF.map_id _
  | active p r s =>
    cases r with
    | zero => rw [emit, PMF.map_comp]; exact PMF.map_id _
    | succ r =>
      rw [emit, PMF.map_comp, stepLaw, ← erase_refine, PMF.map_comp]
      rfl

noncomputable def logged : PMF (Log d a × Option (ExitResult I)) :=
  (Recorded.history (emit src) (actionLimit d.schedule) (Work.initial d).val).map
    fun z => (z.1, check d (output z.2))

theorem logged_eq : (logged src).map Prod.snd = solveLaw src := by
  have he := Recorded.erase (emit src) (runLaw src) (by intro; rfl)
    (by intro n s; rw [runLaw, erase_step]) (actionLimit d.schedule) (Work.initial d).val
  unfold logged solveLaw
  rw [← he, PMF.map_comp, PMF.map_comp]
  rfl

end BlockFlow.Ipm.Nonlinear.Tape.Installed
