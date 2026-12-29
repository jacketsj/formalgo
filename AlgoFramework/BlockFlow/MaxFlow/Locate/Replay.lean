import BlockFlow.MaxFlow.Locate.Conditional

/-!
# Success of the bounded search on nested tickets

One tape drives the numerical iterations at each threshold. The
outer law chooses another list only after seeing the current search
interval. The deterministic method receives the resulting finite
list of lists. The returned maximum has an integral witness.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Impl.Stage BlockFlow.Gen
open scoped ENNReal

variable {T : Type} (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (u : ℕ → P.Improver ℝ T)
    (draw : ℕ → P.Setup → Cursor ℝ P.n P.redEdges P.redEdges → PMF T)

/-- The adaptive outer ticket law, including the terminal read. -/
noncomputable def searchTickets : PMF (List (List T)) :=
  StopTape.tickets (P.locateAction orig cap u) (P.locateDraw orig cap u draw)
    (P.searchBudget + 1) (P.cached SearchState.start)

/-- Failure allowance including all threshold actions. -/
noncomputable def locateRisk (risk : ℝ≥0∞) := ((P.searchBudget + 1 : ℕ) : ℝ≥0∞) *
  P.queryRisk risk

-- Sketch: Exact evaluation is ordinary replay, including an early answer.
theorem locate_replay (ts : List (List T)) (s : Cache P.m) :
    evalExact (StopTape.run (P.locateStep orig cap u) none ts s) =
      StopTape.replay (P.locateAction orig cap u) none ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [StopTape.run, StopTape.replay, evalExact_bind]
    unfold locateAction
    cases evalExact (P.locateStep orig cap u s t) with
    | inl s' => exact ih s'
    | inr a => rfl

-- Sketch: The live cache starts at the zero flow. Each successful
-- outer action consumes rank, and all supported lists fit the actual cap.
theorem locateM_almost (hcap : ∀ e, 0 < P.cap e)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {risk : ℝ≥0∞} (hu : P.LocalGuarantee u draw hcap risk) :
    Almost ((P.searchTickets orig cap u draw).map
      (fun ts => evalExact (P.locateM orig cap u ts))) P.Located (P.locateRisk risk) := by
  have hstart : P.Cached (P.cached SearchState.start) := ⟨_, rfl⟩
  have hm := StopTape.replay_almost (P.locateAction orig cap u)
    (P.locateDraw orig cap u draw) P.Cached Cache.rank P.Located
    (fun _ _ => Nat.succ_pos _) (P.locate_step_almost orig cap u draw hcap ho hc hu)
    none (P.searchBudget + 1) _ hstart P.cache_start_rank.le
  apply Almost.map
  refine hm.monoOn ?_
  intro ts ht h
  have hl := StopTape.length_le _ _ _ _ _ ht
  simp only [locateM, P.searchInit_value cap hc, List.take_of_length_le hl, P.locate_replay]
  exact h

end BlockFlow.MaxFlow.Input
