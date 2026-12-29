import BlockFlow.Impl.Shortcut.Pair
import BlockFlow.Gen.Shortcut.Store.LocalRun

/-!
# Budgeted opaque local elimination

The scalar implementation repeats pairing at a vertex until its indexed
degree is zero, or the supplied surgery allowance is exhausted. Failure
is explicit on invalid inputs. Exact evaluation agrees with the proved
indexed reference loop whenever the budget covers that loop's counted
pairings. A result-dependent scalar ledger charges at most three requests
per completed pairing, with the supplied fuel bounding even failed runs.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Data and structural counters of a completed local elimination. -/
structure LocalReply (A V : Type) (k : ℕ) where
  store : Store A V k
  pairs : ℕ
  skipped : ℕ
  touched : List V

/-- Corresponding exact indexed reference result. -/
def LocalReply.interpret (idx : V ↪ Fin k) (r : LocalReply ℝ V k) :
    ArcStore.LocalRunResult V := ⟨r.store.interpret idx, r.pairs, r.skipped, r.touched⟩

/-- A local loop limited by the remaining global pairing allowance. -/
def localRun (idx : V ↪ Fin k) (v : V) (s : Store A V k) (budget : ℕ) :
    Method (OpRet A) (Option (LocalReply A V k)) :=
  if s.degree idx v = 0 then pure (some ⟨s, 0, 0, []⟩)
  else match budget with
    | 0 => pure none
    | b + 1 => do
      let r ← pairStep idx s v
      match r with
      | none => pure none
      | some pair =>
        let rest ← localRun idx v pair.store b
        pure (rest.map fun out => ⟨out.store, 1 + out.pairs,
          pair.skipped + out.skipped, pair.touched ++ out.touched⟩)

-- Sketch: Degree zero returns the current store for either fuel case.
theorem localRun_zero (idx : V ↪ Fin k) (v : V) (s : Store A V k) (budget : ℕ)
    (hz : s.degree idx v = 0) :
    localRun idx v s budget = pure (some ⟨s, 0, 0, []⟩) := by
  cases budget <;> simp [localRun, hz]

/-- Scalar ledger precise on successful local runs and bounded by fuel
on failures, including all shape-level replies. -/
def LocalBill (budget : ℕ) (out : Option (LocalReply A V k)) (spent : ℕ) : Prop :=
  match out with
  | none => spent ≤ 3 * budget
  | some r => r.pairs ≤ budget ∧ spent ≤ 3 * r.pairs

-- Sketch: At most three scalar requests are paid for one pairing. A
-- successful recursive local run reports its actual count, so the local
-- ledger adds three for the current pairing. If failure occurs, the full
-- remaining budget still pays for the attempted operations.
theorem localRun_accounts (idx : V ↪ Fin k) (v : V) (s : Store A V k)
    (budget hCost : ℕ) :
    (localRun idx v s budget).Accounts (opFee hCost) (LocalBill budget) := by
  induction budget generalizing s with
  | zero =>
    by_cases hz : s.degree idx v = 0
    · rw [localRun_zero idx v s 0 hz]
      exact ⟨le_rfl, le_rfl⟩
    · simp only [localRun, hz, if_false]
      exact le_rfl
  | succ b ih =>
    by_cases hz : s.degree idx v = 0
    · rw [localRun_zero idx v s (b + 1) hz]
      exact ⟨Nat.zero_le _, le_rfl⟩
    simp only [localRun, hz, if_false]
    rw [Method.accounts_bind]
    refine (pairStep_within idx s v hCost).weaken ?_
    intro r fee hfee
    cases r with
    | none =>
      change fee + 0 ≤ 3 * (b + 1)
      omega
    | some pair =>
      rw [Method.accounts_bind]
      refine (ih pair.store).weaken ?_
      intro rest spent hspent
      cases rest with
      | none =>
        change fee + (spent + 0) ≤ 3 * (b + 1)
        change spent ≤ 3 * b at hspent
        omega
      | some out =>
        change 1 + out.pairs ≤ b + 1 ∧ fee + (spent + 0) ≤ 3 * (1 + out.pairs)
        change out.pairs ≤ b ∧ spent ≤ 3 * out.pairs at hspent
        omega

-- Sketch: Every result-dependent ledger clause bounds total scalar fees
-- by three times the supplied allowance.
theorem localRun_within (idx : V ↪ Fin k) (v : V) (s : Store A V k)
    (budget hCost : ℕ) : (localRun idx v s budget).Within (opFee hCost) (3 * budget) := by
  refine (localRun_accounts idx v s budget hCost).weaken ?_
  intro r spent hs
  cases r with
  | none => exact hs
  | some out => exact hs.2.trans (Nat.mul_le_mul_left 3 hs.1)

-- Sketch: Induct over the successful reference local-loop bound. A positive
-- degree forces a legal reference pairing. Exact scalar evaluation realizes
-- this same pairing, and the total recorded pair count ensures that the
-- opaque loop has fuel for it and every subsequent pair.
theorem localRun_eval (idx : V ↪ Fin k) (v : V) (s : Store ℝ V k)
    (fuel budget : ℕ) (r : ArcStore.LocalRunResult V)
    (h : ArcStore.runLocalFuel v (s.interpret idx) fuel = some r) (hb : r.pairs ≤ budget) :
    (evalExact (localRun idx v s budget)).map (LocalReply.interpret idx) = some r := by
  induction fuel generalizing s budget r with
  | zero =>
    by_cases hz : s.degree idx v = 0
    · have hz' : (s.interpret idx).degrees v = 0 := hz
      simp only [ArcStore.runLocalFuel, hz', if_true, Option.some.injEq] at h
      subst r
      rw [localRun_zero idx v s budget hz]
      rfl
    · have hz' : (s.interpret idx).degrees v ≠ 0 := hz
      simp [ArcStore.runLocalFuel, hz'] at h
  | succ fuel ih =>
    by_cases hz : s.degree idx v = 0
    · have hz' : (s.interpret idx).degrees v = 0 := hz
      simp only [ArcStore.runLocalFuel, hz', if_true, Option.some.injEq] at h
      subst r
      rw [localRun_zero idx v s budget hz]
      rfl
    have hz' : (s.interpret idx).degrees v ≠ 0 := hz
    simp only [ArcStore.runLocalFuel, hz', if_false] at h
    cases hr : ArcStore.pairStep (s.interpret idx) v with
    | none => simp [hr] at h
    | some pair =>
      simp only [hr] at h
      change (ArcStore.runLocalFuel v pair.store fuel >>= fun rest => some ⟨rest.store, 1 + rest.pairs,
        pair.skipped + rest.skipped, pair.touched ++ rest.touched⟩) = some r at h
      cases hrest : ArcStore.runLocalFuel v pair.store fuel with
      | none => simp [hrest] at h
      | some rest =>
        rw [hrest] at h
        change some (ArcStore.LocalRunResult.mk rest.store (1 + rest.pairs)
          (pair.skipped + rest.skipped) (pair.touched ++ rest.touched)) = some r at h
        have heq := Option.some.inj h
        subst r
        change 1 + rest.pairs ≤ budget at hb
        cases budget with
        | zero => simp at hb
        | succ budget =>
          have hpair := pairStep_eval idx s v
          rw [hr] at hpair
          cases he : evalExact (pairStep idx s v) with
          | none => simp [he] at hpair
          | some a =>
            simp only [he, Option.map_some, Option.some.injEq] at hpair
            have hstore : a.store.interpret idx = pair.store := congrArg ArcStore.PairResult.store hpair
            have hskip : a.skipped = pair.skipped := congrArg ArcStore.PairResult.skipped hpair
            have htouch : a.touched = pair.touched := congrArg ArcStore.PairResult.touched hpair
            have hrest' : ArcStore.runLocalFuel v (a.store.interpret idx) fuel = some rest := by
              rw [hstore]
              exact hrest
            have hb' : rest.pairs ≤ budget := by omega
            have hi := ih a.store budget rest hrest' hb'
            cases ho : evalExact (localRun idx v a.store budget) with
            | none => simp [ho] at hi
            | some out =>
              simp only [ho, Option.map_some, Option.some.injEq] at hi
              have h₁ := congrArg ArcStore.LocalRunResult.store hi
              have h₂ := congrArg ArcStore.LocalRunResult.pairs hi
              have h₃ := congrArg ArcStore.LocalRunResult.skipped hi
              have h₄ := congrArg ArcStore.LocalRunResult.touched hi
              simp only [localRun, hz, if_false, evalExact_bind, he, ho, evalExact_pure,
                Option.map_some, Option.some.injEq, LocalReply.interpret, ArcStore.LocalRunResult.mk.injEq]
              exact ⟨h₁, congrArg (1 + ·) h₂, congrArg₂ (· + ·) hskip h₃,
                congrArg₂ (· ++ ·) htouch h₄⟩

end BlockFlow.Impl.Shortcut
