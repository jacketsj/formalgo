import BlockFlow.Ipm.Nonlinear.Raw.Solve
import Engine.Recorded

/-! # Work log for the direct sampler

All jobs, including those from bad cut samples, have passed the
numerical guards. A failed trial is charged in full.
-/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Engine Driver Loop

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

structure Job where
  state : IpmState I
  ok : Ready d state
  cuts : Cuts I
  fits : Fits d a ok cuts

noncomputable def slot (s : IpmState I) (h : Ready d s) (cs : Cuts I) :
    Option (Job d a) := by
  classical
  exact if hk : Fits d a h cs then some ⟨s, h, cs, hk⟩ else none

noncomputable def emitRefine (s : IpmState I) :
    PMF (Option (Job d a) × Option (IpmState I)) := by
  classical
  exact if h : Ready d s then
    (sample d a h).bind fun cs =>
      (runTrial d a h cs).map (fun z => (slot d a s h cs, z))
    else PMF.pure (none, none)

theorem erase_refine (s : IpmState I) :
    (emitRefine d a s).map Prod.snd = refine d a s := by
  unfold emitRefine refine
  split
  · rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext cs
    rw [PMF.map_comp]
    exact PMF.map_id _
  · exact PMF.pure_map _ _

noncomputable def emit : State I → PMF (Option (Job d a) × Option (State I))
  | .active p (r + 1) s =>
    (emitRefine d a s).map fun z => (z.1, z.2.map (.active p r))
  | .finished out => (step d a (.finished out)).map fun z => (none,z)
  | .active p 0 s => (step d a (.active p 0 s)).map fun z => (none,z)

theorem erase_step (s : State I) : (emit d a s).map Prod.snd = step d a s := by
  cases s with
  | finished => rw [emit, PMF.map_comp]; exact PMF.map_id _
  | active p r s =>
    cases r with
    | zero => rw [emit, PMF.map_comp]; exact PMF.map_id _
    | succ r =>
      rw [emit, PMF.map_comp, step, ← erase_refine, PMF.map_comp]
      rfl

abbrev Log := Recorded.Log (Job d a) (actionLimit d.schedule)

noncomputable def logged : PMF (Log d a × Option (ExitResult I)) :=
  (Recorded.history (emit d a) (actionLimit d.schedule) (Work.initial d).val).map
    fun z => (z.1, check d (output z.2))

theorem logged_eq : (logged d a).map Prod.snd = solve d a := by
  have he := Recorded.erase (emit d a) (run d a) (by intro; rfl)
    (by intro n s; rw [run, erase_step]) (actionLimit d.schedule) (Work.initial d).val
  unfold logged solve
  rw [← he, PMF.map_comp, PMF.map_comp]
  rfl

end BlockFlow.Ipm.Nonlinear.Raw
