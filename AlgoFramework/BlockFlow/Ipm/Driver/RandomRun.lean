import BlockFlow.Ipm.Driver.RandomStep

/-!
# L6: adaptive composition of the driver actions

Paper §6, final union bound. Run the mathematical step laws until
the rank budget is exhausted, absorbing a finished state and
propagating solver failure as none. Conditional probability bounds
compose by Almost.bind, with no independence assumption on the
intermediate states. The duration rank guarantees that a surviving
run has returned by the budget.
-/

namespace BlockFlow.Ipm.Driver

open Engine BlockFlow.Ipm.Loop
open scoped ENNReal

variable {I : BlockInstance}

/-- Run a bounded number of driver actions, stopping on failure and
absorbing finished states. -/
noncomputable def runActions {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) :
    ℕ → ValidState a gC ε δ → PMF (Option (ValidState a gC ε δ))
  | 0, s => PMF.pure (some s)
  | n + 1, s => (advance bounds facts actions s).bind fun out =>
    match out with
    | none => PMF.pure none
    | some t => runActions bounds facts actions n t

/-- After n actions the failure probability is at most n·risk, and a
surviving state has used n rank units or has already returned. -/
-- Sketch: Induct on n. advance_almost supplies a surviving step with
-- decreased rank; Almost.bind composes its conditional continuation
-- using the induction hypothesis.
theorem runActions_almost {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (n : ℕ) (s : ValidState a gC ε δ) :
    Almost (runActions bounds facts actions n s)
      (fun out => ∃ t : ValidState a gC ε δ, out = some t ∧ rank a t.val ≤ rank a s.val - n)
      ((n : ℝ≥0∞) * risk) := by
  induction n generalizing s with
  | zero =>
    have hgood : ∃ t : ValidState a gC ε δ, some s = some t ∧ rank a t.val ≤ rank a s.val - 0 :=
      ⟨s, rfl, by simp⟩
    unfold Almost
    simp only [runActions, Nat.cast_zero, zero_mul, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq]
    simp
  | succ n ih =>
    have hstep := advance_almost bounds facts actions s
    have hbind : Almost (runActions bounds facts actions (n + 1) s)
        (fun out => ∃ t : ValidState a gC ε δ, out = some t ∧
          rank a t.val ≤ rank a s.val - (n + 1)) (risk + (n : ℝ≥0∞) * risk) := by
      rw [runActions]
      refine hstep.bind ?_
      intro o _ ho
      obtain ⟨t, rfl, hrank⟩ := ho
      refine (ih t).monoOn ?_
      intro out _ hgood
      obtain ⟨z, hz, hRank⟩ := hgood
      exact ⟨z, hz, by omega⟩
    simpa [Nat.cast_succ, add_mul, one_mul, add_comm] using hbind

/-- Read the result only when the driver has finished. -/
def outputState {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ : ℝ} :
    Option (ValidState a gC ε δ) → Option (ExitResult I)
  | some ⟨.finished out, _⟩ => some out
  | _ => none

/-- A full run starts from a valid state and allows its rank budget of actions. -/
noncomputable def runLaw {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (s : ValidState a gC ε δ) :
    PMF (Option (ExitResult I)) :=
  (runActions bounds facts actions (rank a s.val) s).map outputState

/-- The bounded run returns a feasible approximate solution except with
probability at most its initial rank times the conditional risk. -/
-- Sketch: runActions_almost gives rank zero on every good outcome;
-- the rank of an active state is positive, so any such state has
-- finished. Its retained invariant is precisely Solved.
theorem runLaw_almost {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (s : ValidState a gC ε δ) :
    Almost (runLaw bounds facts actions s)
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol) ((rank a s.val : ℝ≥0∞) * risk) := by
  apply Almost.map
  refine (runActions_almost bounds facts actions (rank a s.val) s).monoOn ?_
  intro out _ hgood
  obtain ⟨⟨t, ht⟩, rfl, hr⟩ := hgood
  have hr0 : rank a t = 0 := by
    change rank a t ≤ rank a s.val - rank a s.val at hr
    simpa using hr
  cases t with
  | finished o => exact ⟨o, rfl, ht⟩
  | active p r state =>
    exact False.elim ((Nat.ne_of_gt (a.rank_pos p r)) hr0)

/-- Every returned result meets the solution specification, independent
of the probability bound. -/
-- Sketch: A supported return is the image of some finished subtype state,
-- whose invariant contains Solved.
theorem runLaw_sound {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (s : ValidState a gC ε δ)
    {out : ExitResult I} (ho : some out ∈ (runLaw bounds facts actions s).support) :
    Solved ε δ out := by
  unfold runLaw at ho
  rw [PMF.support_map] at ho
  obtain ⟨o, _, h⟩ := ho
  cases o with
  | none => cases h
  | some t =>
    rcases t with ⟨z, hz⟩
    cases z with
    | active p r state => cases h
    | finished sol =>
      change some sol = some out at h
      cases h
      exact hz

/-- Full mathematical IPM law starting at the supplied point. -/
noncomputable def startLaw {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) : PMF (Option (ExitResult I)) :=
  runLaw bounds facts actions ⟨initialState a X0, initial_inv bounds facts⟩

/-- The total failure risk from the supplied starting point is at most
(H+D+2)(N+1) times the conditional per-action risk. -/
-- Sketch: Evaluate runLaw_almost at the initial state and apply rank_initial.
theorem startLaw_almost {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) :
    Almost (startLaw bounds facts actions)
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol)
      ((((a.halvings + a.doublings + 2) * (a.refinements + 1) : ℕ) : ℝ≥0∞) * risk) := by
  have h := runLaw_almost bounds facts actions ⟨initialState a X0, initial_inv bounds facts⟩
  change Almost (startLaw bounds facts actions) _
    ((a.rank (.penalty 0) a.refinements : ℝ≥0∞) * risk) at h
  rwa [a.rank_initial] at h

end BlockFlow.Ipm.Driver
