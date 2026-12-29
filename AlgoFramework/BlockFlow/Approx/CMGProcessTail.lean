import BlockFlow.Approx.CMGProcess
import BlockFlow.Gen.Contraction
import BlockFlow.Gen.Geometric

/-!
# The cut-matching failure probability on a finite random tape

LRW App. A.4. Independently uniform sign vectors (D18) give multiplicative
expected reduction of the flow-matrix potential by `round_drop`. Assign zero
potential as soon as a balanced cut is found. The balance-only analysis process
agrees with the actual T-round process on tapes of length T. The framework's
real-valued contraction theorem bounds the probability of the remaining bad
event: an unbalanced cut with potential too large for mixing.
-/

namespace BlockFlow.Approx

open BlockFlow Engine Engine.Independent Engine.Stochastic Finset
open BlockFlow.Gen.Contraction BlockFlow.Gen.CutCoords

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The potential counts only executions that have yet to obtain balance. -/
noncomputable def cmgMaskedPot (C : CMGContext G c) (s : CMGState C) : ℝ := by
  classical
  exact if C.balanced s.removed then 0 else fmPot C.padded s.F (C.active s.removed)

-- Sketch: Both raw and masked potentials are nonnegative.
theorem cmgMaskedPot_nonneg (C : CMGContext G c) (s : CMGState C) : 0 ≤ cmgMaskedPot C s := by
  unfold cmgMaskedPot
  split_ifs
  · exact le_rfl
  · exact fmPot_nonneg C.padded (fun v => zero_le_one.trans (C.padded_ge_one v)) s.F _

-- Sketch: Setting the potential to zero cannot increase the nonnegative raw potential.
theorem cmgMaskedPot_le (C : CMGContext G c) (s : CMGState C) :
    cmgMaskedPot C s ≤ fmPot C.padded s.F (C.active s.removed) := by
  unfold cmgMaskedPot
  split_ifs
  · exact fmPot_nonneg C.padded (fun v => zero_le_one.trans (C.padded_ge_one v)) s.F _
  · exact le_rfl

-- Sketch: Every sign vector has rational mass 1/card, whose real cast is 1/card in ℝ.
private theorem uniform_avgSign (f : (Fin n → Bool) → ℝ) :
    ∑ σ, ((Law.uniform (Fin n → Bool)).mass σ : ℝ) * f σ = avgSign f := by
  unfold avgSign
  simp only [Law.uniform_mass, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, ← Finset.mul_sum]
  ring

-- Sketch: Finite sums are linear and the average of a constant is that constant.
private theorem avgSign_const_sub (a : ℝ) (f : (Fin n → Bool) → ℝ) :
    avgSign (fun σ => a - f σ) = a - avgSign f := by
  unfold avgSign
  have hc : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div]
  field_simp [hc]

-- Sketch: Expand the expectation of the raw drop from `cmg_round_expected_drop` and move
-- the constant old potential outside the average. Multiply by the uniform law's masses.
private theorem cmg_raw_drift (C : CMGContext G c) (policy : CMGRoundPolicy C)
    (s : CMGState C) (hbal : ¬ C.balanced s.removed) {lam : ℝ} (hlam : 0 < lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n)) :
    ∑ σ, ((Law.uniform (Fin n → Bool)).mass σ : ℝ) *
      fmPot C.padded (cmgStep C policy s σ).F (C.active (cmgStep C policy s σ).removed) ≤
      (1 - 1 / (138240 * lam)) * fmPot C.padded s.F (C.active s.removed) := by
  let choices σ := policy s.removed s.F σ s.removed_sub hbal
  have hdrop := cmg_round_expected_drop C s.removed s.F hlam htail choices
  rw [avgSign_const_sub] at hdrop
  simp_rw [cmgStep_eq C policy s _ hbal]
  rw [uniform_avgSign]
  change avgSign (fun σ => fmPot C.padded (fmUpdate C.padded s.F (choices σ).matching.M)
    (C.active (s.removed ∪ (choices σ).removed))) ≤ _
  calc
    _ ≤ fmPot C.padded s.F (C.active s.removed) -
        fmPot C.padded s.F (C.active s.removed) / (138240 * lam) := by linarith
    _ = _ := by ring

-- Sketch: Before balance the previous masked potential is exactly the raw potential.
-- At each successor masking only decreases it, so `cmg_raw_drift` supplies the contraction.
theorem cmg_masked_drift (C : CMGContext G c) (policy : CMGRoundPolicy C) (s : CMGState C)
    (hstop : (cmgAnalysisProcess C policy).stop s = false) {lam : ℝ} (hlam : 0 < lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n)) :
    ∑ σ, ((Law.uniform (Fin n → Bool)).mass σ : ℝ) *
      cmgMaskedPot C ((cmgAnalysisProcess C policy).step s σ) ≤
      (1 - 1 / (138240 * lam)) * cmgMaskedPot C s := by
  have hbal : ¬ C.balanced s.removed := by
    classical
    simpa [cmgAnalysisProcess] using hstop
  rw [show cmgMaskedPot C s = fmPot C.padded s.F (C.active s.removed) by
    simp [cmgMaskedPot, hbal]]
  apply le_trans _ (cmg_raw_drift C policy s hbal hlam htail)
  exact Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left
    (cmgMaskedPot_le C _) (Rat.cast_nonneg.mpr ((Law.uniform (Fin n → Bool)).nonneg σ)))

-- Sketch: The initial flow matrix is diagonal. Its active padded weight equals dW(A).
-- Apply the bound on the diagonal potential and then mask if balance holds already.
theorem cmgMaskedPot_initial_le (C : CMGContext G c) :
    cmgMaskedPot C (CMGState.initial C) ≤ (n : ℝ) * C.volume C.A := by
  apply (cmgMaskedPot_le C _).trans
  have hm := fmDiagonal_potential_le C.padded
    (fun v => zero_lt_one.trans_le (C.padded_ge_one v)) (C.active ∅)
  have heq := C.active_mass ∅ univ
  have hv : (∑ u ∈ C.active ∅, C.padded u) = C.volume C.A := by
    simpa [cutDemand] using heq
  rw [hv] at hm
  simpa [CMGState.initial] using hm

-- Sketch: Run the balance-only process for T independent draws with masked potential.
-- `tail_le` applies to `CMGState.Inv`, with zero additive drift and contraction given by
-- `cmg_masked_drift`. On every tape of length T, the bounded game has the same state.
-- Its deterministic output is certified; failure of the remaining alternative forces
-- unbalanced state and raw potential > ζ by `success_of_potential`. Hence the bad event
-- implies masked potential ≥ ζ, and event monotonicity gives the claimed probability.
theorem cmgProcess_failure_le (C : CMGContext G c) (policy : CMGRoundPolicy C)
    {lam ζ : ℝ} (hlam : 1 ≤ lam) (hζ : 0 < ζ)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n))
    (hsmall : (n : ℝ) * Real.sqrt ζ ≤ 1 / 2) :
    ((Law.uniform (Fin n → Bool)).probability C.T
      (fun xs => ¬ CMGResult C ((cmgProcess C policy).run xs (CMGState.initial C)).removed) : ℝ) ≤
    (1 - 1 / (138240 * lam)) ^ C.T * ((n : ℝ) * C.volume C.A) / ζ := by
  classical
  let p := cmgAnalysisProcess C policy
  let μ := Law.uniform (Fin n → Bool)
  let s₀ := CMGState.initial C
  let κ := 1 / (138240 * lam)
  have hlam_pos : 0 < lam := by linarith
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    rw [div_le_one (by positivity : 0 < 138240 * lam)]
    linarith
  have hstable : ∀ s : CMGState C, s.Inv → p.stop s = false → ∀ σ, (p.step s σ).Inv := by
    intro s hs hstop σ
    have hbal : ¬ C.balanced s.removed := by simpa [p, cmgAnalysisProcess] using hstop
    change (cmgStep C policy s σ).Inv
    rw [cmgStep_eq C policy s σ hbal]
    exact s.inv_advance hs hbal _
  have hzero : ∀ s, s.Inv → p.stop s = true → cmgMaskedPot C s = 0 := by
    intro s _ hstop
    have hbal := (cmgAnalysisProcess_stop C policy s).mp hstop
    simp [cmgMaskedPot, hbal]
  have htail_bound := tail_le p μ CMGState.Inv (cmgMaskedPot C) hκ0 hκ1
    (show (0 : ℝ) ≤ 0 from le_rfl) hζ hstable (fun s _ => cmgMaskedPot_nonneg C s) hzero
    (fun s _ hs => by simpa [κ, p, μ] using cmg_masked_drift C policy s hs hlam_pos htail)
    C.T s₀ (CMGState.inv_initial C)
  have hbad : ∀ xs, xs.length = C.T →
      ¬ CMGResult C ((cmgProcess C policy).run xs s₀).removed →
      ζ ≤ cmgMaskedPot C (p.run xs s₀) := by
    intro xs hlen hb
    let s := (cmgProcess C policy).run xs s₀
    have hstate := cmgProcess_run_inv C policy xs s₀ (CMGState.inv_initial C)
      (by simp [s₀, CMGState.initial])
    have hEq := cmg_run_eq_analysis C policy xs s₀ (by simp [s₀, CMGState.initial, hlen])
    change s = p.run xs s₀ at hEq
    rw [← hEq]
    have hdet := hstate.1.conclusion hstate.2
    have hbal : ¬ C.balanced s.removed := fun h => hb ⟨hdet, Or.inl h⟩
    rw [show cmgMaskedPot C s = fmPot C.padded s.F (C.active s.removed) by
      simp [cmgMaskedPot, hbal]]
    by_contra hnot
    have hpot : fmPot C.padded s.F (C.active s.removed) ≤ ζ := (lt_of_not_ge hnot).le
    exact hb ⟨hdet, hstate.1.success_of_potential hstate.2 hpot hsmall⟩
  calc
    _ ≤ (μ.probability C.T (fun xs => ζ ≤ cmgMaskedPot C (p.run xs s₀)) : ℝ) := by
      exact_mod_cast μ.probability_mono C.T hbad
    _ ≤ (1 - κ) ^ C.T * cmgMaskedPot C s₀ / ζ := by simpa using htail_bound
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cmgMaskedPot_initial_le C)
        (pow_nonneg (sub_nonneg.mpr hκ1) _)) hζ.le

-- Sketch: Choose enough rounds for geometric contraction to bring the initial upper
-- potential envelope down to ζ δ (`geometric_target`), then divide by ζ.
theorem cmgProcess_failure_le_of_rounds (C : CMGContext G c) (policy : CMGRoundPolicy C)
    {lam ζ δ : ℝ} (hlam : 1 ≤ lam) (hζ : 0 < ζ) (hδ : 0 < δ)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n))
    (hsmall : (n : ℝ) * Real.sqrt ζ ≤ 1 / 2)
    (hrounds : ⌈138240 * lam⌉₊ * BlockFlow.Gen.halvingsFor ((n : ℝ) * C.volume C.A) (ζ * δ) ≤ C.T) :
    ((Law.uniform (Fin n → Bool)).probability C.T
      (fun xs => ¬ CMGResult C ((cmgProcess C policy).run xs (CMGState.initial C)).removed) : ℝ) ≤
      δ := by
  apply (cmgProcess_failure_le C policy hlam hζ htail hsmall).trans
  rw [div_le_iff₀ hζ, mul_comm δ ζ]
  let κ := 1 / (138240 * lam)
  have hlam_pos : 0 < lam := by linarith
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    rw [div_le_one (by positivity : 0 < 138240 * lam)]
    linarith
  have hinv : 1 / κ = 138240 * lam := by simp [κ]
  apply BlockFlow.Gen.geometric_target hκ0 hκ1
    (mul_nonneg (Nat.cast_nonneg _) (C.volume_nonneg _)) (mul_pos hζ hδ)
  rwa [hinv]

end BlockFlow.Approx
