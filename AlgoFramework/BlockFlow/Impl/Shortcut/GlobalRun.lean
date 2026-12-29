import BlockFlow.Impl.Shortcut.GlobalState
import BlockFlow.Gen.Shortcut.Store.Bounds

/-!
# Global opaque elimination with one shared surgery allowance

The active-count fuel bounds vertex iterations. Each successful local
elimination consumes its reported pairing count from a separate global
surgery budget. Thus the entire method pays at most three scalar
requests per available pairing, even on arbitrary shape-level replies.
The budget can be initialized to the proved harmonic pairing bound of
the exact indexed service.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Execute the global loop with bounded vertex and surgery allowances.
A failed queue lookup or local elimination returns none. -/
def runFuel (idx : V ↪ Fin k) (s : GlobalState A V k) (fuel budget : ℕ) :
    Method (OpRet A) (Option (GlobalState A V k)) :=
  if s.remainingCount = 0 then pure (some s)
  else match fuel with
    | 0 => pure none
    | j + 1 =>
      match s.select idx with
      | none => pure none
      | some sel => do
        let loc ← localRun idx sel.vertex s.store budget
        match loc with
        | none => pure none
        | some r => runFuel idx (s.commit idx sel r) j (budget - r.pairs)

/-- Initialize and execute the shared harmonic surgery allowance. -/
def run (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) :
    Method (OpRet A) (Option (GlobalState A V k)) :=
  runFuel idx (start idx vs es) vs.length (GlobalStore.pairingBudget vs.length es.length)

-- Sketch: The loop returns immediately when no designated vertices remain.
theorem runFuel_zero (idx : V ↪ Fin k) (s : GlobalState A V k) (fuel budget : ℕ)
    (hz : s.remainingCount = 0) : runFuel idx s fuel budget = pure (some s) := by
  cases fuel <;> simp [runFuel, hz]

-- Sketch: Pure structural selection performs no scalar requests. On local
-- failure its own ledger is bounded by the remaining budget. On success
-- the ledger charges at most three per reported pair, leaving the
-- remaining budget for the recursive method.
theorem runFuel_within (idx : V ↪ Fin k) (s : GlobalState A V k) (fuel budget hCost : ℕ) :
    (runFuel idx s fuel budget).Within (opFee hCost) (3 * budget) := by
  induction fuel generalizing s budget with
  | zero =>
    by_cases hz : s.remainingCount = 0 <;> simp [runFuel, hz, Method.within_pure]
  | succ fuel ih =>
    by_cases hz : s.remainingCount = 0
    · rw [runFuel_zero idx s _ _ hz]
      exact Method.within_pure _ _
    simp only [runFuel, hz, if_false]
    cases hsel : s.select idx with
    | none => exact Method.within_pure _ _
    | some sel =>
      simp only [Method.Within, Method.accounts_bind]
      refine (localRun_accounts idx sel.vertex s.store budget hCost).weaken ?_
      intro loc fee hfee
      cases loc with
      | none =>
        change fee + 0 ≤ 3 * budget
        exact hfee
      | some r =>
        change r.pairs ≤ budget ∧ fee ≤ 3 * r.pairs at hfee
        refine (ih (s.commit idx sel r) (budget - r.pairs)).weaken ?_
        intro out spent hspent
        omega

-- Sketch: Substitute the explicitly computed initial fuel and pairing budget.
theorem run_within (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) (hCost : ℕ) :
    (run idx vs es).Within (opFee hCost)
      (3 * GlobalStore.pairingBudget vs.length es.length) :=
  runFuel_within _ _ _ _ _

end BlockFlow.Impl.Shortcut.GlobalState
