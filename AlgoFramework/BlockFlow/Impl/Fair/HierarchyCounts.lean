import BlockFlow.Approx.Level.AuxBoundsResponses

/-!
# Uniform numerical schedule for fair auxiliary calls
-/

namespace BlockFlow.Impl.Fair

open BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Fair BlockFlow.Approx.Level Finset

/-- Public iteration counts shared by every auxiliary round and repair. -/
structure FairCounts where
  outer : ℕ
  residual : ℕ
  correction : ℕ

/-- The common computable hierarchy envelope counts. -/
def publicCounts (B r : ℕ) : FairCounts :=
  ⟨fairCallsBound B r, residualMWUBound B r, correctionMWUBound B r⟩

/-- The two fixed MWU accuracies are certified by separate public
counts at every actual auxiliary request with the common row and
quality envelopes. -/
structure FairCounts.Valid {k : ℕ} (s : FairCounts) (cap : Fin k → ℝ)
    (ε q γ : ℝ) (rows : ℕ) : Prop where
  outer_pos : 0 < s.outer
  outer_budget : iterationBudget cap (ε / 4) γ ≤ s.outer
  residual_pos : 0 < s.residual
  residual_budget : Weights.rounds (2 * (rows + 1)) (accuracy ε q s.outer / 36) ≤ s.residual
  correction_pos : 0 < s.correction
  correction_budget : Weights.rounds (2 * (rows + 1)) ((1 / (2 * q)) / 36) ≤ s.correction

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The common hierarchy counts meet both directed provider budgets
for any represented auxiliary capacity vector satisfying its total
capacity envelope, the quality bound and the row-count bound. -/
-- Sketch: The outer count bounds geometric residual progress.
-- Its chosen accuracy has the inverse envelope proved for that
-- count. The two MWU counts follow from the signed-row bound
-- and their own inverse accuracies.
theorem publicCounts_valid (p : Params G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (cap : Fin (m + (n + (n + n))) → ℝ)
    (hcap : ∑ e, cap e ≤ p.auxTotalBound)
    (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ auxQualityBound B r)
    (rows : ℕ) (hrows : 2 * (rows + 1) ≤ fairRowsBound B) :
    (publicCounts B r).Valid cap p.ε q p.γ rows := by
  change (⟨fairCallsBound B r, residualMWUBound B r, correctionMWUBound B r⟩ : FairCounts).Valid
    cap p.ε q p.γ rows
  have hN : 0 < fairCallsBound B r := Nat.succ_pos _
  have hN' : iterationBudget cap (p.ε / 4) p.γ ≤ fairCallsBound B r :=
    (p.iterationBudget_le_bound B r hn hm hW hδ cap hcap).trans (Nat.le_succ _)
  have hq0 : 0 < q := by linarith
  have hη := (accuracy_bounds p.ε_pos (p.ε_le.trans (by norm_num)) hq hN).1
  have hInv := p.invFairAccuracy_le B r hn hm hW hδ
    (N := fairCallsBound B r) le_rfl hq0.le hq'
  have hres := residualMWURounds_le B r hrows hη hInv
  have hcor := correctionMWURounds_le B r hrows hq0 hq'
  have hQ : 0 < auxQualityBound B r := by unfold auxQualityBound; omega
  have hL : 0 < logCount B := logCount_pos B
  have hT := roundBound_ge B r
  have hE : 0 < invEpsBound B r := by
    unfold invEpsBound
    exact Nat.mul_pos (by decide) (pow_pos (by omega : 0 < roundBound B r) _)
  have hI : 0 < invFairAccuracyBound B r :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hN) hQ) hE
  refine ⟨hN, hN', ?_, hres, ?_, hcor⟩
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hL) (pow_pos (Nat.mul_pos (by decide) hI) _)
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hL) (pow_pos (Nat.mul_pos (by decide) hQ) _)

end BlockFlow.Impl.Fair
