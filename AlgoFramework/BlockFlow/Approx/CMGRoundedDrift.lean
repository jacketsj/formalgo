import BlockFlow.Approx.CMGRoundedStep

/-!
# Additive expected drift for the rounded history replay

The scalar approximation has at most T times the per-matching rounding
error. The active padded mass is bounded by the initial game volume.
Retain the original contraction coefficient and charge an additive
4(Tτ)² d(A) to each draw.
-/

namespace BlockFlow.Approx

open Engine Engine.Stochastic Engine.Independent Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

-- Sketch: The active padded degree is the genuine remaining degree,
-- whose sum is bounded by the initial mass.
theorem CMGContext.active_rstMass_le (C : CMGContext G c) (R : Finset (Fin n)) :
    rstMass (C.active R) C.padded ≤ C.volume C.A := by
  have hh := C.active_mass R univ
  have heq : rstMass (C.active R) C.padded = C.volume (C.A \ R) := by
    simpa [rstMass, BlockFlow.Gen.CutCoords.cutDemand] using hh
  rw [heq]
  exact rstMass_mono (fun v _ => C.weight_nonneg v) sdiff_subset

-- Sketch: The uniform finite law assigns reciprocal cardinality
-- to each sign vector; factor it out of the sum.
private theorem rounded_uniform_avg (f : (Fin n → Bool) → ℝ) :
    ∑ σ, ((Law.uniform (Fin n → Bool)).mass σ : ℝ) * f σ = avgSign f := by
  unfold avgSign
  simp only [Law.uniform_mass, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, ← Finset.mul_sum]
  ring

-- Sketch: Finite sums are linear, and averaging a constant preserves it.
private theorem rounded_avg_const_sub (a : ℝ) (f : (Fin n → Bool) → ℝ) :
    avgSign (fun σ => a - f σ) = a - avgSign f := by
  unfold avgSign
  have hc : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div]
  field_simp [hc]

-- Sketch: On each sign use the true matrix behind the history and the
-- certified matching selected from its rounded scalar projection. The good
-- signs supply the robust drift inequality; every sign has nonnegative drop.
theorem cmgRounded_expected_drop (round : ℝ → ℝ) {C : CMGContext G c}
    (p : CMGPrepared C) (oracle : CMGScalarOracle C p) (s : CMGSparseState C)
    (hs : CMGRoundedInv s) (hb : ¬ C.balanced s.removed) {τ lam : ℝ}
    (hτ : 0 ≤ τ) (hr : ∀ x, |round x - x| ≤ τ) (hlam : 1 ≤ lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n)) :
    fmPot C.padded s.logical.F (C.active s.removed) / (138240 * lam) ≤
      avgSign (fun σ => fmPot C.padded s.logical.F (C.active s.removed) +
        4 * ((C.T : ℝ) * τ) ^ 2 * C.volume C.A -
        fmPot C.padded (cmgRoundedStep round C p oracle s σ).logical.F
          (C.active (cmgRoundedStep round C p oracle s σ).removed)) := by
  let F := s.logical.F
  let Ap := C.active s.removed
  let ρ := (C.T : ℝ) * τ
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hne : Ap.Nonempty := C.active_nonempty s.removed_sub hb
  have hn : 0 < n := by
    obtain ⟨v, _⟩ := hne
    exact Nat.zero_lt_of_lt v.isLt
  let reply σ := oracle s.removed (cmgRoundedScalar round C s σ) s.removed_sub hb
  let r σ := (reply σ).roundedRound σ _ s.removed_sub hb (p.cut_eq _ _)
  let An σ := C.active (s.removed ∪ (r σ).removed)
  have hAn : ∀ σ, An σ ⊆ Ap := by
    intro σ
    unfold An Ap
    rw [C.active_union]
    exact sdiff_subset
  have hstep : ∀ σ, (cmgRoundedStep round C p oracle s σ).logical = s.logical.advanceOther (r σ) := by
    intro σ
    rw [cmgRoundedStep_eq round C p oracle s σ hb]
    exact s.advance_rounded_logical _ _ _ hb (p.cut_eq _ _)
  let old := fmPot C.padded F Ap
  let new σ := fmPot C.padded (fmUpdate C.padded F (r σ).matching.M) (An σ)
  let allowance := 4 * ρ ^ 2 * C.volume C.A
  have heq : ∀ σ, fmPot C.padded (cmgRoundedStep round C p oracle s σ).logical.F
      (C.active (cmgRoundedStep round C p oracle s σ).removed) = new σ := by
    intro σ
    change fmPot C.padded (cmgRoundedStep round C p oracle s σ).logical.F
      (C.active (cmgRoundedStep round C p oracle s σ).logical.removed) = _
    rw [hstep σ]
    rfl
  simp_rw [heq]
  change old / (138240 * lam) ≤ avgSign (fun σ => old + allowance - new σ)
  apply cmg_good_avg C.padded (fun v => zero_le_one.trans (C.padded_ge_one v)) F Ap hn lam
    (by linarith) htail
  · intro σ
    have hh := cmg_drop_nonneg C.padded C.padded_ge_one F (r σ).matching.M Ap (An σ) (hAn σ)
      (r σ).matching.nonneg (r σ).matching.symmetric
      (fun u v h => (r σ).matching.surviving (r σ).split.right_sub h) (r σ).matching.degree_le
    have ha : 0 ≤ allowance := by unfold allowance; positivity [C.volume_nonneg C.A]
    change 0 ≤ old + allowance - new σ
    change 0 ≤ old - new σ at hh
    linarith
  · intro σ hg
    have hh := (r σ).robust_good_drop F hne hρ hlam
      (cmgRoundedScalar_near round hs σ τ hτ hr) hg
    have hm := mul_le_mul_of_nonneg_left (C.active_rstMass_le s.removed)
      (show 0 ≤ 4 * ρ ^ 2 by positivity)
    change _ ≤ old - new σ + 4 * ρ ^ 2 * rstMass Ap C.padded at hh
    change _ ≤ old + allowance - new σ
    unfold allowance
    linarith

-- Sketch: Expand the shifted drop expectation, and mask the potential
-- after a balanced state, which can only decrease the new raw potential.
theorem cmgRounded_masked_drift (round : ℝ → ℝ) {C : CMGContext G c}
    (p : CMGPrepared C) (oracle : CMGScalarOracle C p) (s : CMGSparseState C)
    (hs : CMGRoundedInv s) (hb : ¬ C.balanced s.removed) {τ lam : ℝ}
    (hτ : 0 ≤ τ) (hr : ∀ x, |round x - x| ≤ τ) (hlam : 1 ≤ lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n)) :
    ∑ σ, ((Law.uniform (Fin n → Bool)).mass σ : ℝ) *
      cmgMaskedPot C (cmgRoundedStep round C p oracle s σ).logical ≤
      (1 - 1 / (138240 * lam)) * cmgMaskedPot C s.logical +
        4 * ((C.T : ℝ) * τ) ^ 2 * C.volume C.A := by
  have hh := cmgRounded_expected_drop round p oracle s hs hb hτ hr hlam htail
  rw [rounded_avg_const_sub] at hh
  have hmask : cmgMaskedPot C s.logical = fmPot C.padded s.logical.F (C.active s.removed) := by
    simp [cmgMaskedPot, CMGSparseState.logical, hb]
  rw [hmask]
  refine (sum_le_sum (fun σ (_ : σ ∈ univ) => mul_le_mul_of_nonneg_left
    (cmgMaskedPot_le C _) (Rat.cast_nonneg.mpr ((Law.uniform (Fin n → Bool)).nonneg σ)))).trans ?_
  rw [rounded_uniform_avg]
  change avgSign (fun σ => fmPot C.padded (cmgRoundedStep round C p oracle s σ).logical.F
    (C.active (cmgRoundedStep round C p oracle s σ).removed)) ≤ _
  calc
    _ ≤ fmPot C.padded s.logical.F (C.active s.removed) +
        4 * ((C.T : ℝ) * τ) ^ 2 * C.volume C.A -
        fmPot C.padded s.logical.F (C.active s.removed) / (138240 * lam) := (le_sub_iff_add_le).mpr (by
      simpa only [add_comm] using (le_sub_iff_add_le).mp hh)
    _ = _ := by ring

end BlockFlow.Approx
