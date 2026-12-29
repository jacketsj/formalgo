import BlockFlow.Impl.Shortcut.RationalLocalBound
import BlockFlow.Impl.Shortcut.GlobalRun

/-!
# Global elimination retains its input width

Queue selection and commit perform only structural work. Their
retained numerical state is the bounded local record store. The
complete elimination trace never multiplies width by the number
of pairings or vertices.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] {k D M d m : ℕ}
variable (idx : V ↪ Fin k)

-- Sketch: Termination returns the existing store; each successful
-- local run commits its checked store unchanged.
theorem runFuel_bounded (s : GlobalState ℚ V k) (fuel budget : ℕ)
    (h : s.store.Bounded D M) :
    RatPost (runFuel idx s fuel budget)
      (fun out => ∀ r, out = some r → r.store.Bounded D M) := by
  induction fuel generalizing s budget with
  | zero =>
    by_cases hz : s.remainingCount = 0
    · rw [runFuel_zero idx s _ _ hz]
      exact RatPost.pure (by intro r hr; cases Option.some.inj hr; exact h)
    · simp only [runFuel,hz,if_false]; exact RatPost.pure (by simp)
  | succ j ih =>
    by_cases hz : s.remainingCount = 0
    · rw [runFuel_zero idx s _ _ hz]
      exact RatPost.pure (by intro r hr; cases Option.some.inj hr; exact h)
    · simp only [runFuel,hz,if_false]
      cases hsel : s.select idx with
      | none => exact RatPost.pure (by simp)
      | some sel =>
        refine (localRun_bounded idx sel.vertex s.store budget h).bind fun out hout => ?_
        cases out with
        | none => exact RatPost.pure (by simp)
        | some r => exact ih (s.commit idx sel r) (budget-r.pairs) (hout r rfl)

-- Sketch: Each local trace uses the common input bound, and
-- the local postcondition gives the invariant at the next vertex.
theorem runFuel_trace (s : GlobalState ℚ V k) (fuel budget : ℕ)
    (h : s.store.Bounded D M) (hD : 0 < D) (hd : D ≤ 2 ^ d) (hm : M ≤ 2 ^ m) :
    RatWidthTrace (d+m+1) (runFuel idx s fuel budget) := by
  induction fuel generalizing s budget with
  | zero =>
    by_cases hz : s.remainingCount = 0 <;> simp only [runFuel,hz,if_true,if_false] <;>
      exact RatTrace.pure _
  | succ j ih =>
    by_cases hz : s.remainingCount = 0
    · rw [runFuel_zero idx s _ _ hz]; exact RatTrace.pure _
    · simp only [runFuel,hz,if_false]
      cases hsel : s.select idx with
      | none => exact RatTrace.pure _
      | some sel =>
        refine (localRun_trace idx sel.vertex s.store budget h hD hd hm).bind
          (localRun_bounded idx sel.vertex s.store budget h) fun out hout => ?_
        cases out with
        | none => exact RatTrace.pure _
        | some r => exact ih (s.commit idx sel r) (budget-r.pairs) (hout r rfl)

-- Sketch: Initialization places checked records into empty slots.
theorem start_bounded (vs : List V) (es : List (Record ℚ V))
    (he : ∀ a ∈ es, a.Bounded D M) : (start idx vs es).store.Bounded D M :=
  Store.bounded_empty.insertAll idx es he

-- Sketch: Apply the global induction to the initialized store.
theorem run_bounded (vs : List V) (es : List (Record ℚ V))
    (he : ∀ a ∈ es, a.Bounded D M) :
    RatPost (run idx vs es) (fun out => ∀ r, out = some r → r.store.Bounded D M) :=
  runFuel_bounded idx _ _ _ (start_bounded idx vs es he)

-- Sketch: The initialized store has the same input-width bound.
theorem run_trace (vs : List V) (es : List (Record ℚ V))
    (he : ∀ a ∈ es, a.Bounded D M) (hD : 0 < D) (hd : D ≤ 2 ^ d) (hm : M ≤ 2 ^ m) :
    RatWidthTrace (d+m+1) (run idx vs es) :=
  runFuel_trace idx _ _ _ (start_bounded idx vs es he) hD hd hm

end BlockFlow.Impl.Shortcut.GlobalState
