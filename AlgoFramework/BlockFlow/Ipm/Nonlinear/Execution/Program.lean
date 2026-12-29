import BlockFlow.Ipm.Nonlinear.Execution.Loop

/-! # Initialize once, retain stage parameters and check the final answer -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

variable (c : Costs I) (f : Refinement I) (src : CutSource d a)

noncomputable def execute (d : Problem I) (xs : List ℕ) (i : ℕ) :
    Code (Reply (ExitResult I)) := do
  let init ← (Stage.startM d c.calls).link exact
  let s : State I := .active (.penalty 0) d.schedule.refinements init.real
  let z ← iterate c f d init.st xs (actionLimit d.schedule) i s
  let out ← (Stage.checkM c.calls d (Raw.output z.1)).link exact
  pure (out,z.2)

theorem execute_eq (hf : Correct f src) (xs : List ℕ) (i : ℕ) :
    observe (execute c f d xs i) = solveTape src xs i := by
  simp only [execute, observe_bind, observe_link, observe_pure,
    Stage.startM_initial d c.valid c.ranks c.ranked c.calls c.correct,
    Stage.startM_eval d c.valid c.ranks c.ranked c.calls c.correct,
    Stage.checkM_eval c.valid c.ranks c.ranked c.calls d c.correct]
  rw [solveTape, solveM, run_map]
  have he := iterate_eq c f src hf xs _ i _ (initial_live d)
  unfold Work.initial initialState at he
  dsimp only at he
  rw [he]
  rfl

noncomputable def executeFee (d : Problem I) (T b : ℕ) :=
  Stage.publicFee d T + (actionLimit d.schedule * (Stage.publicFee d T + b) + Stage.publicFee d T)

theorem execute_within (hf : Correct f src) {hCost T b : ℕ} (hc : c.Priced hCost T)
    (hb : Bounded f d hCost b) (xs : List ℕ) (i : ℕ) :
    (execute c f d xs i).Within (opFee hCost) (executeFee d T b) := by
  unfold execute executeFee
  refine (link_exact_within (Stage.startM_public_within d c.valid c.calls hCost T hc)).bind_ensures
    (link_exact_eval _) ?_
  intro z he
  subst z
  dsimp only
  rw [Stage.startM_initial d c.valid c.ranks c.ranked c.calls c.correct,
    Stage.startM_eval d c.valid c.ranks c.ranked c.calls c.correct]
  refine (iterate_within c f src hf hc hb xs _ i _ (initial_live d)).bind ?_
  intro t
  exact (link_exact_within (Stage.checkM_public_within d c.valid c.calls hCost T hc _)).bind
    (m := 0) fun _ => Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Execution
