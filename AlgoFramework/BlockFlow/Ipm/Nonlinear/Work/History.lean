import BlockFlow.Ipm.Nonlinear.Work.Record

/-! # The distribution of the actual calls on a driver path

An action logs one optional saddle request. The log is defined even
when the solve aborts. The projection theorem is an equality of laws,
so it applies to every event, including failure.
-/
namespace BlockFlow.Ipm.Nonlinear.Work

open Driver Gen.Curvature Start

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

abbrev Log (n : ℕ) := Fin n → Option (Job d a)

noncomputable def history : (n : ℕ) → Live d → PMF (Log d a n × Option (Live d))
  | 0,s => PMF.pure (Fin.elim0,some s)
  | n+1,s => (recordedStep d a s).bind fun first =>
    match first.2 with
    | none => PMF.pure (Fin.cons first.1 (fun _ => none),none)
    | some t => (history n t).map fun rest => (Fin.cons first.1 rest.1,rest.2)

-- Sketch: Erase each step before binding the continuation. The
-- inactive suffix after a failed step contains only empty entries.
theorem history_eq (n : ℕ) (s : Live d) :
    (history d a n s).map Prod.snd =
      runActions d.bounds d.facts (actions d a) n s := by
  induction n generalizing s with
  | zero => exact PMF.pure_map _ _
  | succ n ih =>
    rw [history, PMF.map_bind, runActions, ← recordedStep_eq, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext ⟨c,o⟩
    cases o with
    | none => exact PMF.pure_map _ _
    | some t =>
      rw [PMF.map_comp]
      exact ih t

noncomputable def initial : Live d :=
  ⟨initialState d.schedule (liftStart I d.f0), initial_inv d.bounds d.facts⟩

noncomputable def logged :=
  (history d a (actionLimit d.schedule) (initial d)).map fun z =>
    (z.1, outputState z.2)

-- Sketch: The initial rank is exactly the schedule's action allowance.
theorem logged_eq : (logged d a).map Prod.snd = Block.Capped.law d a := by
  have hr : rank d.schedule (initial d).val = actionLimit d.schedule :=
    d.schedule.rank_initial
  change _ = (runActions d.bounds d.facts (actions d a)
    (rank d.schedule (initial d).val) (initial d)).map outputState
  unfold logged
  rw [hr, ← history_eq, PMF.map_comp, PMF.map_comp]
  rfl

def jobs {n : ℕ} (l : Log d a n) := (List.ofFn l).filterMap id

theorem jobs_length {n : ℕ} (l : Log d a n) : (jobs d a l).length ≤ n := by
  simpa [jobs] using (List.length_filterMap_le (f := id) (l := List.ofFn l))

end BlockFlow.Ipm.Nonlinear.Work
