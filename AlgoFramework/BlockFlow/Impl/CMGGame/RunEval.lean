import BlockFlow.Impl.CMGGame.Run
import BlockFlow.Approx.CMGSparseProcess

/-!
# Exact bounded game execution

Induct over the actual remaining round allowance. The represented
balance test agrees with the mathematical process's stop test,
while the count test is enforced by fuel. A successful round
represents precisely the reference successor. Thus every exact
opaque run represents the computed sparse game over the same tape.
-/

namespace BlockFlow.Impl.CMGGame

open Engine Engine.Stochastic BlockFlow.Spec BlockFlow.Approx

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

-- Sketch: On an unbalanced state the sparse process invokes exactly
-- the scalar reply used in roundM_eval.
theorem sparseStep_advance (q : CMGPrepared C) (oracle : CMGFairOracle C)
    (t : CMGSparseState C) (σ : Fin n → Bool) (hbal : ¬ C.balanced t.removed) :
    cmgSparseStep C q oracle t σ =
      t.advance (cmgScalarReply C q oracle t.removed
        (projectionReplay q.padded t.records σ) t.removed_sub hbal) := by
  have hb : ¬ q.balanced t.removed := fun h => hbal ((q.balanced_eq t.removed).mp h)
  simp [cmgSparseStep, hb]

-- Sketch: The budget limit gives a true stop decision on every state
-- whose count has exhausted the available rounds.
theorem sparseProcess_stop_count (q : CMGPrepared C) (oracle : CMGFairOracle C)
    (t : CMGSparseState C) (hc : C.T ≤ t.count) :
    (cmgSparseProcess C q oracle).stop t = true := by
  simp [cmgSparseProcess, hc]

-- Sketch: A balanced state always stops, independently of its count.
theorem sparseProcess_stop_balance (q : CMGPrepared C) (oracle : CMGFairOracle C)
    (t : CMGSparseState C) (hb : C.balanced t.removed) :
    (cmgSparseProcess C q oracle).stop t = true := by
  have h := (q.balanced_eq t.removed).mpr hb
  simp [cmgSparseProcess, h]

-- Sketch: Both stop alternatives are false.
theorem sparseProcess_continue (q : CMGPrepared C) (oracle : CMGFairOracle C)
    (t : CMGSparseState C) (hc : t.count < C.T) (hb : ¬ C.balanced t.removed) :
    (cmgSparseProcess C q oracle).stop t = false := by
  have h : ¬ q.balanced t.removed := fun ht => hb ((q.balanced_eq t.removed).mp ht)
  simp [cmgSparseProcess, h, not_le.mpr hc]

-- Sketch: Induct over fuel and the tape. When fuel is zero, the
-- represented count has reached T. For a nonempty tape and positive
-- fuel, compare balance, then apply exact round linkage and the
-- induction hypothesis on the represented successor.
theorem runM_eval {p : Prepared ℝ n} (hp : p.Rep C)
    (q : CMGPrepared C) (parent : Fin n → Bool) (hparent : ∀ v, parent v = decide (v ∈ C.A))
    (call : FairCall ℝ n m) (oracle : CMGFairOracle C) (hcall : call.Refines C oracle)
    (fuel : ℕ) (xs : List (Fin n → Bool)) (s : State ℝ n m) (t : CMGSparseState C)
    (hs : s.Rep t) (hbudget : s.count + fuel = C.T) :
    ∃ u, evalExact (runM G c parent C.φ C.ε p call fuel xs s) = some u ∧
      u.Rep ((cmgSparseProcess C q oracle).run xs t) := by
  induction fuel generalizing xs s t with
  | zero =>
    have hct : C.T ≤ t.count := by rw [← hs.count]; omega
    refine ⟨s, rfl, ?_⟩
    cases xs with
    | nil => exact hs
    | cons σ xs =>
      rw [Process.run, sparseProcess_stop_count q oracle t hct, if_pos rfl]
      exact hs
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨s, rfl, hs⟩
    | cons σ xs =>
      have hb := balancedM_eval hp t.removed s.removedBit hs.removed
      by_cases hbal : C.balanced t.removed
      · refine ⟨s, ?_, ?_⟩
        · unfold runM
          rw [evalExact_bind, hb]
          simp [hbal, evalExact_pure]
        · rw [Process.run, sparseProcess_stop_balance q oracle t hbal, if_pos rfl]
          exact hs
      · let z := projectionReplay q.padded t.records σ
        let reply := cmgScalarReply C q oracle t.removed z t.removed_sub hbal
        obtain ⟨next, he, hr⟩ := roundM_eval hp hs q parent hparent call oracle hcall σ hbal
        have hnext : next.Rep (t.advance reply) := hr
        have htc : t.count < C.T := by rw [← hs.count]; omega
        have hc : next.count + fuel = C.T := by
          rw [hnext.count]
          change t.count + 1 + fuel = C.T
          rw [← hs.count]
          omega
        obtain ⟨u, hu, hur⟩ := ih xs next (t.advance reply) hnext hc
        refine ⟨u, ?_, ?_⟩
        · unfold runM
          rw [evalExact_bind, hb]
          simp only [hbal, decide_false, Bool.false_eq_true, if_false, evalExact_bind, he]
          exact hu
        · rw [Process.run, sparseProcess_continue q oracle t htc hbal, if_neg (by decide : false ≠ true)]
          change u.Rep ((cmgSparseProcess C q oracle).run xs (cmgSparseStep C q oracle t σ))
          rw [sparseStep_advance q oracle t σ hbal]
          exact hur

end BlockFlow.Impl.CMGGame
