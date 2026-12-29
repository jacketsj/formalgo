import BlockFlow.Approx.CMGParameters
import BlockFlow.Gen.FiniteLawPMF

/-!
# Exported probabilistic cut-matching contract (L9 → L10)

LRW Thm 5.11, with the D19 certificates. The cut-matching analysis is carried
out against the finite rational law of the explicit sign-vector tape; the
`Almost` interface below is the same law transported to PMF, allowing callers
to compose the success events with `Almost.bind`.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen Engine Engine.Independent Engine.Stochastic Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Explicit independent sign-vector tape for the chosen round budget. -/
noncomputable def cmgTape (C : CMGContext G c) : PMF (List (Fin n → Bool)) :=
  tapePMF (Law.uniform (Fin n → Bool)) C.T

/-- Output distribution of the cut-matching process for an admissible adaptive round policy. -/
noncomputable def cmgResultLaw (C : CMGContext G c) (policy : CMGRoundPolicy C) :
    PMF (Finset (Fin n)) :=
  (cmgTape C).map (fun xs => ((cmgProcess C policy).run xs (CMGState.initial C)).removed)

-- Sketch: Every tape in the support has exactly T draws. Correctness of the Process model
-- guarantees the sparse and bounded cut, with its D19 boundary certificate, on each such tape.
theorem cmgResultLaw_deterministic (C : CMGContext G c) (policy : CMGRoundPolicy C)
    (R : Finset (Fin n)) (hR : R ∈ (cmgResultLaw C policy).support) : CMGDeterministic C R := by
  rw [cmgResultLaw, PMF.support_map, Set.mem_image] at hR
  obtain ⟨xs, hxs, rfl⟩ := hR
  exact cmgProcess_run_conclusion C policy xs (tapePMF_length _ _ hxs).ge

-- Sketch: The finite-law failure bound transfers to `Almost` by the exact tape PMF bridge.
theorem cmgTape_almost (C : CMGContext G c) (policy : CMGRoundPolicy C)
    {δ : ℝ} (hδ : 0 < δ) (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    Almost (cmgTape C)
      (fun xs => CMGResult C ((cmgProcess C policy).run xs (CMGState.initial C)).removed)
      (ENNReal.ofReal δ) :=
  tapePMF_almost _ _ _ (cmgProcess_failure_le_budget C policy hδ hT)

-- Sketch: The output is obtained by a deterministic map of the random tape. Every
-- such mapped output retains the successful alternative with the same failure bound.
theorem cmgResultLaw_almost (C : CMGContext G c) (policy : CMGRoundPolicy C)
    {δ : ℝ} (hδ : 0 < δ) (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    Almost (cmgResultLaw C policy) (CMGResult C) (ENNReal.ofReal δ) :=
  Almost.map _ (cmgTape_almost C policy hδ hT)

end BlockFlow.Approx
