import BlockFlow.Approx.CMGConclusion
import Engine.RandomDynamics

/-!
# The T-round cut-matching Dynamics and Process model (L9)

LRW App. A: each round consumes a sign vector as in D18 and advances by an
admissible cut-matching round. Balance or exhaustion of the T-round budget
terminates the game. The relation is independent of the round policy; any
policy satisfying `CMGRound` yields a Process whose model refines it.

For the tail analysis we also use the same Process with only the balance
stop test. It agrees with the bounded process on all tapes within the budget.
-/

namespace BlockFlow.Approx

open BlockFlow Engine Engine.Stochastic Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The relational cut-matching model. The count ensures every legal step uses one round. -/
def cmgModel (C : CMGContext G c) : Dynamics (CMGState C) (Finset (Fin n)) where
  step s t := s.count < C.T ∧ ¬ C.balanced s.removed ∧
    ∃ σ : Fin n → Bool, ∃ r : CMGRound C s.removed s.F σ, t = s.advance r
  returns s R := (C.balanced s.removed ∨ C.T ≤ s.count) ∧ s.removed = R

/-- A policy resolves the partition, fair pair and matching, given the next sign vector. -/
noncomputable def cmgStep (C : CMGContext G c) (policy : CMGRoundPolicy C)
    (s : CMGState C) (σ : Fin n → Bool) : CMGState C := by
  classical
  exact if h : C.balanced s.removed then s
    else s.advance (policy s.removed s.F σ s.removed_sub h)

/-- The algorithmic stochastic process, stopping after at most T fair-cut calls. -/
noncomputable def cmgProcess (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    Process (Fin n → Bool) (CMGState C) where
  stop s := by classical exact decide (C.balanced s.removed ∨ C.T ≤ s.count)
  step := cmgStep C policy

/-- The same transition for the tail proof, with balance as the stopping test.
The first T draws of the game agree with this process. -/
noncomputable def cmgAnalysisProcess (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    Process (Fin n → Bool) (CMGState C) where
  stop s := by classical exact decide (C.balanced s.removed)
  step := cmgStep C policy

-- Sketch: The bounded process stops exactly at the balance or count condition.
theorem cmgProcess_stop (C : CMGContext G c) (policy : CMGRoundPolicy C) (s : CMGState C) :
    (cmgProcess C policy).stop s = true ↔ C.balanced s.removed ∨ C.T ≤ s.count := by
  classical
  simp [cmgProcess]

-- Sketch: Negate the disjunction of stop conditions.
theorem cmgProcess_running (C : CMGContext G c) (policy : CMGRoundPolicy C) (s : CMGState C) :
    (cmgProcess C policy).stop s = false ↔ s.count < C.T ∧ ¬ C.balanced s.removed := by
  classical
  simp [cmgProcess, and_comm]

-- Sketch: The analysis process stops exactly at the balance condition.
theorem cmgAnalysisProcess_stop (C : CMGContext G c) (policy : CMGRoundPolicy C) (s : CMGState C) :
    (cmgAnalysisProcess C policy).stop s = true ↔ C.balanced s.removed := by
  classical
  simp [cmgAnalysisProcess]

-- Sketch: An unbalanced state uses the supplied policy and one round update.
theorem cmgStep_eq (C : CMGContext G c) (policy : CMGRoundPolicy C) (s : CMGState C)
    (σ : Fin n → Bool) (h : ¬ C.balanced s.removed) :
    cmgStep C policy s σ = s.advance (policy s.removed s.F σ s.removed_sub h) := by
  classical
  simp [cmgStep, h]

-- Sketch: Every non-stopped process step supplies its drawn sign vector and a legal round.
-- The stop predicate coincides with the model's return predicate.
theorem cmgProcess_refines (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    ((cmgProcess C policy).model CMGState.removed).Refines (cmgModel C) where
  step := by
    rintro s t ⟨hstop, σ, rfl⟩
    obtain ⟨ht, hbal⟩ := (cmgProcess_running C policy s).mp hstop
    exact ⟨ht, hbal, σ, policy s.removed s.F σ s.removed_sub hbal, cmgStep_eq C policy s σ hbal⟩
  returns := fun _ _ h => ⟨(cmgProcess_stop C policy _).mp h.1, h.2⟩

-- Sketch: The invariant starts by assumption, is preserved by every admissible round,
-- and at a return its actual charge is bounded by T charges.
theorem cmgModel_correct (C : CMGContext G c) :
    (cmgModel C).Correct (fun s R => s.Inv → s.count ≤ C.T → CMGDeterministic C R) := by
  apply (cmgModel C).byInvariant
    (fun s R => s.Inv → s.count ≤ C.T → CMGDeterministic C R)
    (fun i s => i.Inv → i.count ≤ C.T → s.Inv ∧ s.count ≤ C.T)
  · intro s hinv ht
    exact ⟨hinv, ht⟩
  · intro i s t hi hstep hinv ht
    obtain ⟨hs, _⟩ := hi hinv ht
    obtain ⟨hr, hbal, σ, r, rfl⟩ := hstep
    refine ⟨s.inv_advance hs hbal r, ?_⟩
    change s.count + 1 ≤ C.T
    omega
  · intro i s R hi hret hinv ht
    obtain ⟨hs, hst⟩ := hi hinv ht
    change (C.balanced s.removed ∨ C.T ≤ s.count) ∧ s.removed = R at hret
    exact hret.2 ▸ hs.conclusion hst

-- Sketch: Correctness transfers to the policy-specific Process through refinement.
theorem cmgProcess_correct (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    ((cmgProcess C policy).model CMGState.removed).Correct
      (fun s R => s.Inv → s.count ≤ C.T → CMGDeterministic C R) :=
  (cmgModel_correct C).refine (cmgProcess_refines C policy)

-- Sketch: A round decreases the available count T−t by one. This bounds the number of
-- fair-cut calls, including unsuccessful prefixes, independently of the oracle's choice.
theorem cmgModel_duration (C : CMGContext G c) :
    (cmgModel C).Duration (fun s => C.T - s.count) := by
  apply (cmgModel C).byRank
  intro s t hstep
  obtain ⟨ht, _, σ, r, rfl⟩ := hstep
  change C.T - (s.count + 1) < C.T - s.count
  omega

-- Sketch: The policy-specific Process inherits the same bound from its model.
theorem cmgProcess_duration (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    ((cmgProcess C policy).model CMGState.removed).Duration (fun s => C.T - s.count) :=
  (cmgModel_duration C).refine (cmgProcess_refines C policy)

-- Sketch: Induct on the supplied tape. An already stopped state is returned; otherwise
-- the round count increases by one and the remaining tape covers the remaining budget.
theorem cmgProcess_run_done (C : CMGContext G c) (policy : CMGRoundPolicy C)
    (xs : List (Fin n → Bool)) (s : CMGState C) (hlen : C.T - s.count ≤ xs.length) :
    (cmgProcess C policy).stop ((cmgProcess C policy).run xs s) = true := by
  induction xs generalizing s with
  | nil =>
    apply (cmgProcess_stop C policy s).mpr
    exact Or.inr (by simp at hlen; omega)
  | cons σ xs ih =>
    cases hstop : (cmgProcess C policy).stop s with
    | true => simp [Process.run, hstop]
    | false =>
      obtain ⟨ht, hbal⟩ := (cmgProcess_running C policy s).mp hstop
      simp only [Process.run, hstop, Bool.false_eq_true, if_false]
      apply ih
      change C.T - (cmgStep C policy s σ).count ≤ xs.length
      rw [cmgStep_eq C policy s σ hbal]
      change C.T - (s.count + 1) ≤ xs.length
      simp only [List.length_cons] at hlen
      omega

-- Sketch: Every prefix preserves the invariant and stays within the count budget.
theorem cmgProcess_run_inv (C : CMGContext G c) (policy : CMGRoundPolicy C)
    (xs : List (Fin n → Bool)) (s : CMGState C) (hs : s.Inv) (ht : s.count ≤ C.T) :
    ((cmgProcess C policy).run xs s).Inv ∧ ((cmgProcess C policy).run xs s).count ≤ C.T := by
  induction xs generalizing s with
  | nil => exact ⟨hs, ht⟩
  | cons σ xs ih =>
    cases hstop : (cmgProcess C policy).stop s with
    | true => simpa [Process.run, hstop] using And.intro hs ht
    | false =>
      obtain ⟨hlt, hbal⟩ := (cmgProcess_running C policy s).mp hstop
      simp only [Process.run, hstop, Bool.false_eq_true, if_false]
      change ((cmgProcess C policy).run xs (cmgStep C policy s σ)).Inv ∧
        ((cmgProcess C policy).run xs (cmgStep C policy s σ)).count ≤ C.T
      rw [cmgStep_eq C policy s σ hbal]
      exact ih _ (s.inv_advance hs hbal _) (by change s.count + 1 ≤ C.T; omega)

-- Sketch: On any tape long enough to finish, correctness of `.model` gives the
-- unconditional cut and certificate guarantees, specialized to the initial state.
theorem cmgProcess_run_conclusion (C : CMGContext G c) (policy : CMGRoundPolicy C)
    (xs : List (Fin n → Bool)) (hlen : C.T ≤ xs.length) :
    CMGDeterministic C ((cmgProcess C policy).run xs (CMGState.initial C)).removed :=
  (Process.success (cmgProcess_correct C policy) xs (CMGState.initial C)
    (cmgProcess_run_done C policy xs _ (by simpa [CMGState.initial] using hlen)))
      (CMGState.inv_initial C) (by simp [CMGState.initial])

-- Sketch: If at least one draw remains and the tape fits within T−t, the count test
-- cannot fire. An early balance stop is the same in both processes. Otherwise their
-- updates agree and induction applies after incrementing the round count.
theorem cmg_run_eq_analysis (C : CMGContext G c) (policy : CMGRoundPolicy C)
    (xs : List (Fin n → Bool)) (s : CMGState C) (hlen : s.count + xs.length ≤ C.T) :
    (cmgProcess C policy).run xs s = (cmgAnalysisProcess C policy).run xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons σ xs ih =>
    simp only [List.length_cons] at hlen
    by_cases hbal : C.balanced s.removed
    · simp [Process.run, (cmgProcess_stop C policy s).mpr (Or.inl hbal),
        (cmgAnalysisProcess_stop C policy s).mpr hbal]
    · have hstop : (cmgProcess C policy).stop s = false :=
        (cmgProcess_running C policy s).mpr ⟨by omega, hbal⟩
      have ha : (cmgAnalysisProcess C policy).stop s = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => hbal ((cmgAnalysisProcess_stop C policy s).mp h)
      simp only [Process.run, hstop, ha, Bool.false_eq_true, if_false]
      change (cmgProcess C policy).run xs (cmgStep C policy s σ) =
        (cmgAnalysisProcess C policy).run xs (cmgStep C policy s σ)
      apply ih
      rw [cmgStep_eq C policy s σ hbal]
      change s.count + 1 + xs.length ≤ C.T
      omega

end BlockFlow.Approx
