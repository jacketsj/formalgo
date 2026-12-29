import BlockFlow.Approx.CMGSparseState
import BlockFlow.Approx.CMGAlmost

/-!
# Sparse stochastic cut-matching process

Replay the stored sparse matching history on each new sign vector.
The scalar round provider chooses sets and produces the next matching.
For every tape the indexed sparse state observes exactly the existing
dense reference process with its deterministic scalar policy. Therefore
all deterministic and probabilistic L9 guarantees transfer directly,
including the D19 boundary certificate.
-/

namespace BlockFlow.Approx

open Engine Engine.Stochastic Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The actual game transition computes a scalar projection from sparse
records and invokes the round provider. -/
noncomputable def cmgSparseStep (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) (s : CMGSparseState C) (σ : Fin n → Bool) : CMGSparseState C := by
  classical
  exact if h : p.balanced s.removed then s
  else
    let z := projectionReplay p.padded s.records σ
    let hb := fun hbal => h ((p.balanced_eq s.removed).mpr hbal)
    let reply := cmgScalarReply C p oracle s.removed z s.removed_sub hb
    s.advance reply

/-- The sparse stochastic process stops on balance or after T rounds. -/
noncomputable def cmgSparseProcess (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) : Process (Fin n → Bool) (CMGSparseState C) where
  stop s := by classical exact decide (p.balanced s.removed ∨ C.T ≤ s.count)
  step := cmgSparseStep C p oracle

-- Sketch: Both balance and count tests agree with their reference tests.
theorem cmgSparseProcess_stop_eq (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) (s : CMGSparseState C) :
    (cmgSparseProcess C p oracle).stop s = (cmgProcess C (cmgIndexedPolicy C p oracle)).stop s.logical := by
  simp [cmgSparseProcess, cmgProcess, p.balanced_eq, CMGSparseState.logical]

-- Sketch: Sparse replay equals the normalized projection of the observed
-- matrix. Both policies therefore consume the identical scalar projection
-- and execute the identical scalar reply. Committing this actual reply
-- refines the reference dense update by the history append identity.
theorem cmgSparseStep_logical (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) (s : CMGSparseState C) (σ : Fin n → Bool) :
    (cmgSparseStep C p oracle s σ).logical =
      cmgStep C (cmgIndexedPolicy C p oracle) s.logical σ := by
  classical
  by_cases hbal : C.balanced s.removed
  · have hp := (p.balanced_eq s.removed).mpr hbal
    have hb : C.balanced s.logical.removed := hbal
    simp [cmgSparseStep, hp, cmgStep, hb]
  · have hp : ¬ p.balanced s.removed := fun h => hbal ((p.balanced_eq s.removed).mp h)
    have hb : ¬ C.balanced s.logical.removed := hbal
    have hz : projectionReplay p.padded s.records σ = fmProj C.padded s.logical.F σ := by
      rw [p.padded_eq, projectionReplay_correct]
      rfl
    simp only [cmgSparseStep, hp, dite_false, cmgStep_eq C (cmgIndexedPolicy C p oracle) _ _ hb]
    unfold cmgIndexedPolicy
    rw [hz]
    exact s.advance_logical _ σ _ hbal rfl (p.cut_eq _ _)

-- Sketch: Induct over the tape. The stop tests coincide at every corresponding
-- state, and every actual transition refines the reference transition.
theorem cmgSparseProcess_run_eq (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) (xs : List (Fin n → Bool)) (s : CMGSparseState C) :
    ((cmgSparseProcess C p oracle).run xs s).logical =
      (cmgProcess C (cmgIndexedPolicy C p oracle)).run xs s.logical := by
  induction xs generalizing s with
  | nil => rfl
  | cons σ xs ih =>
    have hstop := cmgSparseProcess_stop_eq C p oracle s
    cases h : (cmgSparseProcess C p oracle).stop s
    · have hd := hstop.symm.trans h
      simp only [Process.run, h, hd, Bool.false_eq_true, if_false]
      rw [ih]
      change (cmgProcess C (cmgIndexedPolicy C p oracle)).run xs (cmgSparseStep C p oracle s σ).logical =
        (cmgProcess C (cmgIndexedPolicy C p oracle)).run xs (cmgStep C (cmgIndexedPolicy C p oracle) s.logical σ)
      rw [cmgSparseStep_logical]
    · have hd := hstop.symm.trans h
      simp [Process.run, h, hd]

-- Sketch: Tape-by-tape equality gives the deterministic conclusion of the
-- bounded reference dynamics, on every sufficiently long tape.
theorem cmgSparseProcess_run_conclusion (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) (xs : List (Fin n → Bool)) (hlen : C.T ≤ xs.length) :
    CMGDeterministic C ((cmgSparseProcess C p oracle).run xs (CMGSparseState.initial C)).removed := by
  have h := cmgSparseProcess_run_eq C p oracle xs (CMGSparseState.initial C)
  rw [CMGSparseState.initial_logical] at h
  have hr := congrArg CMGState.removed h
  change ((cmgSparseProcess C p oracle).run xs (CMGSparseState.initial C)).removed = _ at hr
  exact hr.symm ▸ cmgProcess_run_conclusion C (cmgIndexedPolicy C p oracle) xs hlen

/-- Output law of the actual sparse process, for the same sign-vector tape. -/
noncomputable def cmgSparseResultLaw (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) : PMF (Finset (Fin n)) :=
  (cmgTape C).map (fun xs => ((cmgSparseProcess C p oracle).run xs (CMGSparseState.initial C)).removed)

-- Sketch: The actual and reference output maps agree pointwise on the tape.
theorem cmgSparseResultLaw_eq (C : CMGContext G c) (p : CMGPrepared C) (oracle : CMGFairOracle C) :
    cmgSparseResultLaw C p oracle = cmgResultLaw C (cmgIndexedPolicy C p oracle) := by
  unfold cmgSparseResultLaw cmgResultLaw
  congr 1
  funext xs
  have h := cmgSparseProcess_run_eq C p oracle xs (CMGSparseState.initial C)
  rw [CMGSparseState.initial_logical] at h
  exact congrArg CMGState.removed h

-- Sketch: The existing reference failure theorem applies to the explicit
-- scalar policy. Equality of the output laws transfers it to sparse execution.
theorem cmgSparseResultLaw_almost (C : CMGContext G c) (p : CMGPrepared C) (oracle : CMGFairOracle C)
    {δ : ℝ} (hδ : 0 < δ) (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    Almost (cmgSparseResultLaw C p oracle) (CMGResult C) (ENNReal.ofReal δ) := by
  rw [cmgSparseResultLaw_eq]
  exact cmgResultLaw_almost C _ hδ hT

end BlockFlow.Approx
