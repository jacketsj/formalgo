import BlockFlow.Impl.Shortcut.RationalStore
import BlockFlow.Impl.Shortcut.Local

/-!
# Rational pairing and local elimination

The cast preserves every slot, incidence count and lazy lookup.
Every successful pairing therefore uses the same two records and
related replacement list. The local elimination follows the same
bounded sequence of pairings and returns the same structural counts.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec

variable {V : Type} [DecidableEq V] {k : ℕ}

/-- Cast the retained store of a pairing and keep its counters. -/
def PairReply.toReal (r : PairReply ℚ V k) : PairReply ℝ V k := ⟨r.store.toReal, r.skipped, r.touched⟩

/-- Cast the completed local store, preserving all counters. -/
def LocalReply.toReal (r : LocalReply ℚ V k) : LocalReply ℝ V k :=
  ⟨r.store.toReal, r.pairs, r.skipped, r.touched⟩

-- Sketch: Both trim operations have identical suffixes. Matching
-- live-head lookups select the same handles. The splice link and
-- store cast laws give the related updated stores.
theorem pairStep_rat (idx : V ↪ Fin k) (s : Store ℚ V k) (v : V) :
    RatLink (fun a b => a.map PairReply.toReal = b) (pairStep idx s v) (pairStep idx s.toReal v) := by
  simp only [pairStep, Store.trimAdj_toReal, Store.headRecord_toReal]
  cases hi : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx true v with
  | none => exact RatLink.pure rfl
  | some pa =>
    obtain ⟨i,a⟩ := pa
    cases ho : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx false v with
    | none => exact RatLink.pure rfl
    | some pb =>
      obtain ⟨j,b⟩ := pb
      simp only [hi, ho, Option.map_some]
      refine (Record.splice_rat a b).bind fun es es' hes => ?_
      apply RatLink.pure
      simp only [Option.map_some, PairReply.toReal, Store.insertAll_toReal, Store.erase_toReal]
      change es.map Record.toReal = es' at hes
      rw [hes]
      rfl

-- Sketch: Induct on the local pairing budget. The degree test agrees
-- through casting. If a pairing succeeds, its store and counters
-- give the related arguments for the next budgeted iteration.
theorem localRun_rat (idx : V ↪ Fin k) (v : V) (s : Store ℚ V k) (budget : ℕ) :
    RatLink (fun a b => a.map LocalReply.toReal = b)
      (localRun idx v s budget) (localRun idx v s.toReal budget) := by
  induction budget generalizing s with
  | zero =>
    by_cases h : s.degree idx v = 0
    · rw [localRun_zero idx v s _ h, localRun_zero idx v s.toReal _ (by rwa [Store.degree_toReal])]
      exact RatLink.pure rfl
    · simp only [localRun, Store.degree_toReal, h, if_false]
      exact RatLink.pure rfl
  | succ budget ih =>
    by_cases h : s.degree idx v = 0
    · rw [localRun_zero idx v s _ h, localRun_zero idx v s.toReal _ (by rwa [Store.degree_toReal])]
      exact RatLink.pure rfl
    · simp only [localRun, Store.degree_toReal, h, if_false]
      refine (pairStep_rat idx s v).bind fun a b hab => ?_
      change a.map PairReply.toReal = b at hab
      subst b
      cases a with
      | none => exact RatLink.pure rfl
      | some a =>
        simp only [Option.map_some]
        refine (ih a.store).bind fun r r' hr => ?_
        change r.map LocalReply.toReal = r' at hr
        subst r'
        apply RatLink.pure
        cases r <;> rfl

end BlockFlow.Impl.Shortcut
