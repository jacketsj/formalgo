import BlockFlow.Impl.Shortcut.GlobalMeasureStep
import BlockFlow.Impl.Shortcut.GlobalRun

/-!
# Eager measured global shortcut elimination

Use the measured queue selection and bounded measured local loop on
every step, preserving their work charges even when the algorithm
returns none. The successful continuation commits the same heap
notifications as before and decreases the shared surgery budget.
Erasing the added meter gives exactly the original opaque method.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- The global controller using measured eager storage operations. -/
def runFuelMeasured (idx : V ↪ Fin k) (s : GlobalState A V k) (fuel budget : ℕ) :
    Method (OpRet A) (Charged (Option (GlobalState A V k))) :=
  if s.remainingCount = 0 then pure ⟨some s, 4⟩
  else match fuel with
    | 0 => pure ⟨none, 4⟩
    | j + 1 =>
      let sel := selectMeasured (readCell idx s.active) (s.store.degree idx) s.queueLen s.heap
      match sel.value with
      | none => pure ⟨none, sel.cost + 4⟩
      | some r => do
        let loc ← localMeasured idx r.vertex s.store budget
        match loc.value with
        | none => pure ⟨none, sel.cost + loc.cost + 4⟩
        | some lr =>
          let commit := commitMeasured idx s r lr
          let rest ← runFuelMeasured idx commit.value j (budget - lr.pairs)
          pure ⟨rest.value, sel.cost + loc.cost + commit.cost + rest.cost + 4⟩

-- Sketch: The degree-zero exit agrees. Erase selection, local
-- elimination and commit meters, then apply the same property
-- to the bounded continuation.
theorem runFuelMeasured_value (idx : V ↪ Fin k) (s : GlobalState A V k) (fuel budget : ℕ) :
    Charged.value <$> runFuelMeasured idx s fuel budget = runFuel idx s fuel budget := by
  induction fuel generalizing s budget with
  | zero => by_cases hz : s.remainingCount = 0 <;> simp [runFuelMeasured, runFuel, hz]
  | succ fuel ih =>
    by_cases hz : s.remainingCount = 0
    · simp [runFuelMeasured, runFuel, hz]
    simp only [runFuelMeasured, runFuel, hz, if_false]
    let sel := selectMeasured (readCell idx s.active) (s.store.degree idx) s.queueLen s.heap
    have hsel : sel.value = s.select idx := selectMeasured_value _ _ _ _
    rw [← hsel]
    cases h : sel.value with
    | none => rfl
    | some r =>
      change Charged.value <$> (localMeasured idx r.vertex s.store budget >>= _) =
        (localRun idx r.vertex s.store budget >>= _)
      rw [← bind_pure_comp, bind_assoc]
      conv_rhs => rw [← localMeasured_value, ← bind_pure_comp, bind_assoc]
      apply congrArg (fun f => localMeasured idx r.vertex s.store budget >>= f)
      funext loc
      simp only [pure_bind]
      cases hl : loc.value with
      | none => rfl
      | some lr =>
        rw [bind_assoc]
        simp only [pure_bind, commitMeasured_value]
        rw [bind_pure_comp, ih]

/-- The actual measured initialized elimination, using the same
harmonic pairing allowance as the original opaque service. -/
def runMeasured (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) :
    Method (OpRet A) (Charged (Option (GlobalState A V k))) := do
  let start := startMeasured idx vs es
  let out ← runFuelMeasured idx start.value vs.length (GlobalStore.pairingBudget vs.length es.length)
  pure ⟨out.value, start.cost + out.cost⟩

-- Sketch: Eager initialization is equal to the original initialized
-- state. Erasing the global-loop meter gives the original method.
theorem runMeasured_value (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) :
    Charged.value <$> runMeasured idx vs es = run idx vs es := by
  unfold runMeasured run
  rw [← bind_pure_comp, bind_assoc]
  simp only [pure_bind, startMeasured_value]
  rw [bind_pure_comp, runFuelMeasured_value]

end BlockFlow.Impl.Shortcut.GlobalState
