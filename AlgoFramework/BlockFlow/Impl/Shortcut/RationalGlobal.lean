import BlockFlow.Impl.Shortcut.RationalLocal
import BlockFlow.Impl.Shortcut.GlobalRun

/-!
# Rational global elimination refinement

The priority heap and active membership are pure indexed data;
only the stored scalar record amounts require a cast. Initializing,
selecting and committing all commute with casting. Consequently the
bounded global run follows the same heap choices and local pairing
counts at rational and real scalar type.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut Engine.Priority

variable {V : Type} [DecidableEq V] {k : ℕ}

/-- Cast the record store and leave all discrete state untouched. -/
def toReal (s : GlobalState ℚ V k) : GlobalState ℝ V k :=
  ⟨s.store.toReal, s.active, s.remainingCount, s.heap, s.queueLen,
    s.pairs, s.skipped, s.pushes, s.pops, s.charge⟩

-- Sketch: The initialized store cast theorem gives the same degree
-- vector, hence the identical integer heap entries and counters.
theorem start_toReal (idx : V ↪ Fin k) (vs : List V) (es : List (Record ℚ V)) :
    (start idx vs es).toReal = start idx vs (es.map Record.toReal) := by
  unfold start toReal
  rw [← Store.empty_toReal, ← Store.insertAll_toReal]
  rfl

-- Sketch: Selection reads only natural degree cells and active bits.
theorem select_toReal (idx : V ↪ Fin k) (s : GlobalState ℚ V k) : s.toReal.select idx = s.select idx := rfl

-- Sketch: The notification list and priority heap observe the same
-- counts, while casting the local store is the retained operation.
theorem commit_toReal (idx : V ↪ Fin k) (s : GlobalState ℚ V k) (sel : SelectResult (heapQ V))
    (loc : LocalReply ℚ V k) : (commit idx s sel loc).toReal = commit idx s.toReal sel loc.toReal := rfl

-- Sketch: The vertex counter, heap selection and local pairing
-- counts are shared. Induct on the global fuel, carrying the
-- cast store and equal remaining surgery allowance.
theorem runFuel_rat (idx : V ↪ Fin k) (s : GlobalState ℚ V k) (fuel budget : ℕ) :
    RatLink (fun a b => a.map toReal = b) (runFuel idx s fuel budget) (runFuel idx s.toReal fuel budget) := by
  induction fuel generalizing s budget with
  | zero =>
    by_cases h : s.remainingCount = 0
    · rw [runFuel_zero idx s _ _ h, runFuel_zero idx s.toReal _ _ h]
      exact RatLink.pure rfl
    · have h' : s.toReal.remainingCount ≠ 0 := h
      simp only [runFuel, h, h', if_false]
      exact RatLink.pure rfl
  | succ fuel ih =>
    by_cases h : s.remainingCount = 0
    · rw [runFuel_zero idx s _ _ h, runFuel_zero idx s.toReal _ _ h]
      exact RatLink.pure rfl
    · have h' : s.toReal.remainingCount ≠ 0 := h
      simp only [runFuel, h, h', if_false, select_toReal]
      cases hsel : s.select idx with
      | none => exact RatLink.pure rfl
      | some sel =>
        refine (localRun_rat idx sel.vertex s.store budget).bind fun r r' hr => ?_
        change r.map LocalReply.toReal = r' at hr
        subst r'
        cases r with
        | none => exact RatLink.pure rfl
        | some r =>
          simp only [Option.map_some]
          rw [← commit_toReal]
          exact ih (s.commit idx sel r) (budget - r.pairs)

-- Sketch: Initialization cast and unchanged list length reduce
-- the global run to the bounded fuel simulation.
theorem run_rat (idx : V ↪ Fin k) (vs : List V) (es : List (Record ℚ V)) :
    RatLink (fun a b => a.map toReal = b) (run idx vs es) (run idx vs (es.map Record.toReal)) := by
  unfold run
  rw [← start_toReal, List.length_map]
  exact runFuel_rat idx _ _ _

end BlockFlow.Impl.Shortcut.GlobalState
