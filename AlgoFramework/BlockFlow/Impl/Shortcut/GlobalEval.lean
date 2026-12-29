import BlockFlow.Impl.Shortcut.GlobalRun

/-!
# Exact global-loop simulation

The reference indexed run supplies the selected snapshots, local
pairing paths, and cumulative pairing count. A budget covering that
count is sufficient for each exact local simulation and its suffix.
The opaque global run therefore implements the verified indexed run
while enforcing one shared scalar-work allowance on every reply path.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] {k : ℕ}

/-- Expose the selected snapshot and local result of a successful
reference step. -/
theorem reference_step_some {s next : GlobalStore V} (h : s.step = some next) :
    ∃ sel loc, takeLiveFuel (heapM V) s.active s.store.degrees s.queueLen s.heap = some sel ∧
      ArcStore.runLocal s.store sel.vertex = some loc ∧ next = s.commit sel loc := by
  unfold GlobalStore.step at h
  cases he : takeLiveFuel (heapM V) s.active s.store.degrees s.queueLen s.heap with
  | none => simp [he] at h
  | some sel =>
    cases hl : ArcStore.runLocal s.store sel.vertex with
    | none => simp [he, hl] at h
    | some loc =>
      have hnext : next = s.commit sel loc := by
        simpa [he, hl, eq_comm] using h
      exact ⟨sel, loc, rfl, hl, hnext⟩

-- Sketch: A completed reference step adds the local count; it cannot
-- reduce the cumulative pairing count.
theorem reference_step_pairs {s next : GlobalStore V} (h : s.step = some next) :
    s.pairs ≤ next.pairs := by
  obtain ⟨sel, loc, _, _, he⟩ := reference_step_some h
  rw [he]
  exact Nat.le_add_right _ _

-- Sketch: A successful reference run adds the nonnegative local counts
-- along its path, proved by induction on the vertex fuel.
theorem reference_run_pairs (s : GlobalStore V) (fuel : ℕ) (out : GlobalStore V)
    (h : GlobalStore.runFuel s fuel = some out) : s.pairs ≤ out.pairs := by
  induction fuel generalizing s out with
  | zero =>
    by_cases hz : s.remainingCount = 0
    · simp [GlobalStore.runFuel, hz] at h
      subst out
      exact le_rfl
    · simp [GlobalStore.runFuel, hz] at h
  | succ fuel ih =>
    by_cases hz : s.remainingCount = 0
    · simp [GlobalStore.runFuel, hz] at h
      subst out
      exact le_rfl
    · cases he : s.step with
      | none => simp [GlobalStore.runFuel, hz, he] at h
      | some next =>
        have hn : GlobalStore.runFuel next fuel = some out := by
          simpa [GlobalStore.runFuel, hz, he] using h
        exact (reference_step_pairs he).trans (ih next out hn)

-- Sketch: Induct on the vertex fuel of a successful reference run.
-- At positive active count, its selected vertex and local result exist.
-- The budget for the complete reference suffix covers this local result
-- since cumulative pairing counts are monotone. The exact local method
-- realizes the same result, commit commutes with interpretation, and the
-- remaining budget covers the reference suffix.
theorem runFuel_eval (idx : V ↪ Fin k) (s : GlobalState ℝ V k) (fuel budget : ℕ)
    (out : GlobalStore V) (h : GlobalStore.runFuel (s.interpret idx) fuel = some out)
    (hb : out.pairs - s.pairs ≤ budget) :
    (evalExact (runFuel idx s fuel budget)).map (interpret idx) = some out := by
  induction fuel generalizing s budget out with
  | zero =>
    by_cases hz : s.remainingCount = 0
    · have hz' : (s.interpret idx).remainingCount = 0 := hz
      simp [GlobalStore.runFuel, hz'] at h
      subst out
      rw [runFuel_zero idx s _ _ hz]
      rfl
    · have hz' : (s.interpret idx).remainingCount ≠ 0 := hz
      simp [GlobalStore.runFuel, hz'] at h
  | succ fuel ih =>
    by_cases hz : s.remainingCount = 0
    · have hz' : (s.interpret idx).remainingCount = 0 := hz
      simp [GlobalStore.runFuel, hz'] at h
      subst out
      rw [runFuel_zero idx s _ _ hz]
      rfl
    have hz' : (s.interpret idx).remainingCount ≠ 0 := hz
    cases he : (s.interpret idx).step with
    | none => simp [GlobalStore.runFuel, hz', he] at h
    | some next =>
      have hn : GlobalStore.runFuel next fuel = some out := by
        simpa [GlobalStore.runFuel, hz', he] using h
      obtain ⟨sel, loc, hsel, hloc, hnext⟩ := reference_step_some he
      have hs : s.select idx = some sel := (select_interpret idx s).trans hsel
      have hcount : next.pairs = s.pairs + loc.pairs := by rw [hnext]; rfl
      have hmono := reference_run_pairs next fuel out hn
      have hbudget : loc.pairs ≤ budget := by omega
      have hlf : ArcStore.runLocalFuel sel.vertex (s.store.interpret idx)
          (s.store.degree idx sel.vertex) = some loc := hloc
      have hl := localRun_eval idx sel.vertex s.store _ budget loc hlf hbudget
      cases hactual : evalExact (localRun idx sel.vertex s.store budget) with
      | none => simp [hactual] at hl
      | some r =>
        simp only [hactual, Option.map_some, Option.some.injEq] at hl
        let rest := s.commit idx sel r
        have hrest : rest.interpret idx = next := by
          rw [show rest.interpret idx = (s.interpret idx).commit sel (r.interpret idx)
            from commit_interpret idx s sel r, hl, ← hnext]
        have hrpairs : r.pairs = loc.pairs := congrArg ArcStore.LocalRunResult.pairs hl
        have hrestpairs : rest.pairs = next.pairs := congrArg GlobalStore.pairs hrest
        have hbudget' : out.pairs - rest.pairs ≤ budget - r.pairs := by omega
        have hi := ih rest (budget - r.pairs) out (by rw [hrest]; exact hn) hbudget'
        simp only [runFuel, hz, if_false, hs, evalExact_bind, hactual]
        exact hi

-- Sketch: The initialized exact reference run succeeds on valid balanced
-- records and has its harmonic surgery bound. Its initial interpretation
-- and pair count agree with the opaque initialization, so the chosen budget
-- is sufficient for the entire exact simulation.
theorem run_correct [Fintype V] (idx : V ↪ Fin k) (vs : List V) (es : List (Record ℝ V))
    (hn : vs.Nodup) (hv : ∀ a ∈ es.map Record.arc, a.Valid)
    (hb : ∀ v ∈ vs, balance (es.map Record.arc) v = 0) :
    ∃ out,
      (evalExact (run idx vs es)).map (interpret idx) = some out ∧
        GlobalStore.InitializedSpec vs (es.map Record.arc) out := by
  obtain ⟨out, he, h⟩ := GlobalStore.initialized_correct vs (es.map Record.arc) hn hv hb
  have hs : GlobalStore.runFuel ((start idx vs es).interpret idx) vs.length = some out := by
    rw [start_interpret]
    exact he
  have hbudget : out.pairs - (start idx vs es).pairs ≤
      GlobalStore.pairingBudget vs.length es.length := by
    have hp := h.pairings
    rw [List.length_map] at hp
    exact (Nat.sub_le _ _).trans hp
  exact ⟨out, runFuel_eval idx _ _ _ out hs hbudget, h⟩

end BlockFlow.Impl.Shortcut.GlobalState
