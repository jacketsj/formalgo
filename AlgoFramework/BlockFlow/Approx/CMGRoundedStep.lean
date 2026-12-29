import BlockFlow.Approx.CMGRobustRound
import BlockFlow.Approx.CMGRoundedProjection
import BlockFlow.Approx.CMGProcessTail

/-!
# Rounded sparse cut-matching transition

A scalar reply oracle provides the same fair and matching certificates
for every valid scalar cut. Its implementation can prune greedily.
The bounded computation replays the matching history on a fixed grid;
the balance-only analysis beyond the public budget uses exact scalar
coordinates so that its uniform error invariant remains meaningful.
-/

namespace BlockFlow.Approx

open Engine Engine.Stochastic Engine.Independent Finset BlockFlow.Gen.Shortcut

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Scalar provider, including the ordinary indexed provider and
any source-pruning implementation satisfying its certificate. -/
abbrev CMGScalarOracle (C : CMGContext G c) (p : CMGPrepared C) :=
  ∀ (R : Finset (Fin n)) (q : Fin n → ℝ), R ⊆ C.A → ¬ C.balanced R →
    CMGScalarReply C R (p.cut R q)

/-- True analysis matrix invariant and degree bounds on the stored
sparse records. The latter justify nonexpansiveness of replay. -/
structure CMGRoundedInv {C : CMGContext G c} (s : CMGSparseState C) : Prop where
  logical : s.logical.Inv
  history : ∀ es ∈ s.records, (∀ u v, 0 ≤ symMass es u v) ∧
    ∀ u, ∑ v, symMass es u v ≤ C.padded u

-- Sketch: The empty history represents the initial diagonal matrix.
theorem cmgRoundedInv_initial (C : CMGContext G c) : CMGRoundedInv (CMGSparseState.initial C) := by
  constructor
  · rw [CMGSparseState.initial_logical]
    exact CMGState.inv_initial C
  · simp [CMGSparseState.records, CMGSparseState.initial]

-- Sketch: Commit the round to the logical matrix. Its certificate also
-- provides nonnegative symmetric matching mass and bounded degree.
theorem CMGRoundedInv.advance {C : CMGContext G c} {s : CMGSparseState C}
    (hs : CMGRoundedInv s) {cut : RSTCut (Fin n)} (r : CMGScalarReply C s.removed cut)
    (σ : Fin n → Bool) (q : Fin n → ℝ) (hbal : ¬ C.balanced s.removed)
    (hcut : cut = rstScalarCut (C.active s.removed) C.padded q) : CMGRoundedInv (s.advance r) := by
  constructor
  · rw [s.advance_rounded_logical r σ q hbal hcut]
    exact s.logical.inv_advanceOther hs.logical hbal _
  · intro es he
    change es ∈ (s.history ++ [r.data]).map CMGIndexedResult.records at he
    rw [List.map_append, List.map_cons, List.map_nil] at he
    rcases List.mem_append.mp he with he | he
    · exact hs.history es he
    · have heq := List.mem_singleton.mp he
      subst es
      obtain ⟨cert, hcert, _⟩ := r.valid.matching
      rw [← hcert, ← cert.matrix_eq]
      exact ⟨cert.matching.nonneg, cert.matching.degree_le⟩

/-- Scalar input to a rounded round. Within the public budget this
is exactly the normalized fixed-grid replay. -/
noncomputable def cmgRoundedScalar (round : ℝ → ℝ) (C : CMGContext G c)
    (s : CMGSparseState C) (σ : Fin n → Bool) : Fin n → ℝ :=
  if s.count < C.T then roundedProjectionReplay round C.padded s.records (fun v => sgn (σ v))
  else fmProj C.padded s.logical.F σ

-- Sketch: Replay error is at most count*τ, hence the public uniform
-- bound T*τ. Beyond the budget the exact analysis branch has zero error.
theorem cmgRoundedScalar_near (round : ℝ → ℝ) {C : CMGContext G c}
    {s : CMGSparseState C} (hs : CMGRoundedInv s) (σ : Fin n → Bool)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ x, |round x - x| ≤ τ) :
    ∀ v, |cmgRoundedScalar round C s σ v - fmProj C.padded s.logical.F σ v| ≤ (C.T : ℝ) * τ := by
  intro v
  unfold cmgRoundedScalar
  split_ifs with h
  · have hh := roundedProjectionReplay_sign_near round C.padded s.records σ τ
      (fun v => zero_lt_one.trans_le (C.padded_ge_one v)) hτ hr hs.history v
    rw [s.records_length] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hτ)
  · simp; positivity

/-- One rounded transition, keeping the same deterministic balance test. -/
noncomputable def cmgRoundedStep (round : ℝ → ℝ) (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) (s : CMGSparseState C) (σ : Fin n → Bool) : CMGSparseState C := by
  classical
  exact if h : C.balanced s.removed then s else
    s.advance (oracle s.removed (cmgRoundedScalar round C s σ) s.removed_sub h)

-- Sketch: On a running state the transition is exactly the provider reply.
theorem cmgRoundedStep_eq (round : ℝ → ℝ) (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) (s : CMGSparseState C) (σ : Fin n → Bool)
    (h : ¬ C.balanced s.removed) :
    cmgRoundedStep round C p oracle s σ =
      s.advance (oracle s.removed (cmgRoundedScalar round C s σ) s.removed_sub h) := by
  classical
  simp [cmgRoundedStep, h]

-- Sketch: Every running step supplies a certified scalar round.
theorem cmgRoundedStep_inv (round : ℝ → ℝ) {C : CMGContext G c} (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) {s : CMGSparseState C} (hs : CMGRoundedInv s)
    (σ : Fin n → Bool) (h : ¬ C.balanced s.removed) :
    CMGRoundedInv (cmgRoundedStep round C p oracle s σ) := by
  rw [cmgRoundedStep_eq round C p oracle s σ h]
  exact hs.advance _ σ _ h (p.cut_eq _ _)

/-- Actual bounded game and its balance-only analysis. -/
noncomputable def cmgRoundedProcess (round : ℝ → ℝ) (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) : Process (Fin n → Bool) (CMGSparseState C) where
  stop s := by classical exact decide (C.balanced s.removed ∨ C.T ≤ s.count)
  step := cmgRoundedStep round C p oracle

noncomputable def cmgRoundedAnalysis (round : ℝ → ℝ) (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) : Process (Fin n → Bool) (CMGSparseState C) where
  stop s := by classical exact decide (C.balanced s.removed)
  step := cmgRoundedStep round C p oracle

-- Sketch: Both processes have the same transition and the extra count
-- stop in the bounded process cannot fire while an allowed draw remains.
theorem cmgRounded_run_eq_analysis (round : ℝ → ℝ) (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) (xs : List (Fin n → Bool)) (s : CMGSparseState C)
    (hlen : s.count + xs.length ≤ C.T) :
    (cmgRoundedProcess round C p oracle).run xs s = (cmgRoundedAnalysis round C p oracle).run xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons σ xs ih =>
    simp only [List.length_cons] at hlen
    by_cases hbal : C.balanced s.removed
    · simp [Process.run, cmgRoundedProcess, cmgRoundedAnalysis, hbal]
    · have ht : ¬ C.T ≤ s.count := by omega
      simp [Process.run, cmgRoundedProcess, cmgRoundedAnalysis, hbal, ht]
      apply ih
      rw [cmgRoundedStep_eq round C p oracle s σ hbal]
      change s.count + 1 + xs.length ≤ C.T
      omega

-- Sketch: The count test preserves the budget and the scalar-round
-- invariant holds after each unbalanced running step.
theorem cmgRounded_run_inv (round : ℝ → ℝ) {C : CMGContext G c} (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) (xs : List (Fin n → Bool)) (s : CMGSparseState C)
    (hs : CMGRoundedInv s) (ht : s.count ≤ C.T) :
    CMGRoundedInv ((cmgRoundedProcess round C p oracle).run xs s) ∧
      ((cmgRoundedProcess round C p oracle).run xs s).count ≤ C.T := by
  induction xs generalizing s with
  | nil => exact ⟨hs, ht⟩
  | cons σ xs ih =>
    by_cases h : C.balanced s.removed ∨ C.T ≤ s.count
    · simpa [Process.run, cmgRoundedProcess, h] using And.intro hs ht
    · have hb : ¬ C.balanced s.removed := fun hb => h (Or.inl hb)
      have hlt : s.count < C.T := lt_of_not_ge fun hh => h (Or.inr hh)
      simp only [Process.run, cmgRoundedProcess, h, decide_false, Bool.false_eq_true, if_false]
      apply ih _ (cmgRoundedStep_inv round p oracle hs σ hb)
      rw [cmgRoundedStep_eq round C p oracle s σ hb]
      change s.count + 1 ≤ C.T
      omega

end BlockFlow.Approx
