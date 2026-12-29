import BlockFlow.Approx.CMGRoundedDrift
import BlockFlow.Approx.CMGAlmost
import BlockFlow.Gen.GeometricSlack

/-!
# Rounded CMG failure bound with the unchanged public round count

Use the finite-law potential tail theorem with the additive error from
rounded replay. A full contraction batch gives an extra quarter of
slack at the original count. If the initial graph is already balanced,
its masked potential vanishes. In either case the numerical error may
consume one quarter of the target ζδ.
-/

namespace BlockFlow.Approx

open Engine Engine.Stochastic Engine.Independent Finset BlockFlow.Gen.Contraction BlockFlow.Gen

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

-- Sketch: A nonempty active set contains a padded degree at least
-- one. Its mass is bounded by the original volume.
theorem CMGContext.unbalanced_volume_ge_one (C : CMGContext G c)
    (R : Finset (Fin n)) (hR : R ⊆ C.A) (hb : ¬ C.balanced R) :
    1 ≤ C.volume C.A := by
  obtain ⟨v, hv⟩ := C.active_nonempty hR hb
  exact (C.padded_ge_one v).trans ((single_le_sum
    (fun w (_ : w ∈ C.active R) => zero_le_one.trans (C.padded_ge_one w)) hv).trans
      (C.active_rstMass_le R))

-- Sketch: The public ratio is strictly above one on an initially
-- unbalanced graph (positive integral gap and δ≤1). Apply the slack
-- bound. If balanced initially the masked potential is zero.
theorem cmgRounded_initial_slack (C : CMGContext G c) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    (1 - 1 / (138240 * cmgLambda n)) ^ C.T * cmgMaskedPot C (CMGState.initial C) ≤
      (3 / 4 : ℝ) * (cmgZeta n * δ) := by
  by_cases hbal : C.balanced ∅
  · have hh : cmgMaskedPot C (CMGState.initial C) = 0 := by
      simp [cmgMaskedPot, CMGState.initial, hbal]
    rw [hh, mul_zero]
    positivity [cmgZeta_pos n]
  have hV := C.unbalanced_volume_ge_one ∅ (empty_subset _) hbal
  obtain ⟨v, _⟩ := C.active_nonempty (empty_subset C.A) hbal
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := v.isLt; omega)
  have hu : (1 : ℝ) ≤ (n : ℝ) * C.volume C.A := by nlinarith
  have hz : cmgZeta n * δ ≤ 1 / 4 := by
    have hz1 : cmgZeta n ≤ 1 / 4 := by
      unfold cmgZeta
      have hh : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      calc
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
        _ = _ := by norm_num
    exact (mul_le_mul_of_nonneg_left hδ1 (cmgZeta_pos n).le).trans_eq (by ring : cmgZeta n * 1 = cmgZeta n) |>.trans hz1
  let κ := 1 / (138240 * cmgLambda n)
  have hlam := cmgLambda_ge_one n
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hk1 : κ ≤ 1 := by
    dsimp [κ]
    rw [div_le_one (by positivity : 0 < 138240 * cmgLambda n)]
    linarith
  have hceil : ⌈1 / κ⌉₊ = 138240 * cmgLambdaNat n := by
    simp only [κ, one_div, inv_inv]
    unfold cmgLambda
    rw [show (138240 : ℝ) * cmgLambdaNat n = ((138240 * cmgLambdaNat n : ℕ) : ℝ) by push_cast; ring]
    exact Nat.ceil_natCast _
  have hb : ⌈1 / κ⌉₊ * halvingsFor ((n : ℝ) * C.volume C.A) (cmgZeta n * δ) ≤ C.T := by
    rw [hceil]
    exact (le_max_right 3 _).trans hT
  exact (mul_le_mul_of_nonneg_left (cmgMaskedPot_initial_le C) (pow_nonneg (sub_nonneg.mpr hk1) _)).trans
    (geometric_target_slack hk hk1 (mul_pos (cmgZeta_pos n) hδ) (by linarith) hb)

-- Sketch: Apply the additive contraction bound to the balance-only
-- process. A failing tape of the bounded process has the same state,
-- its deterministic certificate holds by the invariant, and it must
-- have strictly excessive unmasked potential. Event monotonicity plus
-- the geometric slack and the numerical error budget gives δ.
theorem cmgRounded_failure_le (round : ℝ → ℝ) (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) {τ δ : ℝ} (hτ : 0 ≤ τ)
    (hr : ∀ x, |round x - x| ≤ τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T)
    (herr : (C.T : ℝ) * (4 * ((C.T : ℝ) * τ) ^ 2 * C.volume C.A) ≤ cmgZeta n * δ / 4) :
    ((Law.uniform (Fin n → Bool)).probability C.T
      (fun xs => ¬ CMGResult C ((cmgRoundedProcess round C p oracle).run xs (CMGSparseState.initial C)).removed) : ℝ) ≤ δ := by
  classical
  let process := cmgRoundedAnalysis round C p oracle
  let law := Law.uniform (Fin n → Bool)
  let s₀ := CMGSparseState.initial C
  let ψ : CMGSparseState C → ℝ := fun s => cmgMaskedPot C s.logical
  let κ := 1 / (138240 * cmgLambda n)
  let e := 4 * ((C.T : ℝ) * τ) ^ 2 * C.volume C.A
  have hlam := cmgLambda_ge_one n
  have hk : 0 ≤ κ := by dsimp [κ]; positivity
  have hk1 : κ ≤ 1 := by
    dsimp [κ]
    rw [div_le_one (by positivity : 0 < 138240 * cmgLambda n)]
    linarith
  have he : 0 ≤ e := by dsimp [e]; positivity [C.volume_nonneg C.A]
  have hstable : ∀ s : CMGSparseState C, CMGRoundedInv s → process.stop s = false →
      ∀ σ, CMGRoundedInv (process.step s σ) := by
    intro s hs hstop σ
    have hb : ¬ C.balanced s.removed := by simpa [process, cmgRoundedAnalysis] using hstop
    exact cmgRoundedStep_inv round p oracle hs σ hb
  have hzero : ∀ s, CMGRoundedInv s → process.stop s = true → ψ s = 0 := by
    intro s _ hstop
    have hb : C.balanced s.removed := by simpa [process, cmgRoundedAnalysis] using hstop
    simp [ψ, cmgMaskedPot, CMGSparseState.logical, hb]
  have hdrift : ∀ s, CMGRoundedInv s → process.stop s = false →
      (∑ σ, (law.mass σ : ℝ) * ψ (process.step s σ)) ≤ (1 - κ) * ψ s + e := by
    intro s hs hstop
    have hb : ¬ C.balanced s.removed := by simpa [process, cmgRoundedAnalysis] using hstop
    exact cmgRounded_masked_drift round p oracle s hs hb hτ hr hlam (cmgLambda_tail n)
  have ht := tail_le process law CMGRoundedInv ψ hk hk1 he (cmgZeta_pos n) hstable
    (fun s _ => cmgMaskedPot_nonneg C s.logical) hzero hdrift C.T s₀ (cmgRoundedInv_initial C)
  have hbad : ∀ xs, xs.length = C.T →
      ¬ CMGResult C ((cmgRoundedProcess round C p oracle).run xs s₀).removed →
      cmgZeta n ≤ ψ (process.run xs s₀) := by
    intro xs hlen hb
    let s := (cmgRoundedProcess round C p oracle).run xs s₀
    have hstate := cmgRounded_run_inv round p oracle xs s₀ (cmgRoundedInv_initial C)
      (by simp [s₀, CMGSparseState.initial])
    have hEq := cmgRounded_run_eq_analysis round C p oracle xs s₀
      (by simp [s₀, CMGSparseState.initial, hlen])
    change s = process.run xs s₀ at hEq
    rw [← hEq]
    have hdet := hstate.1.logical.conclusion hstate.2
    have hbal : ¬ C.balanced s.removed := fun h => hb ⟨hdet, Or.inl h⟩
    rw [show ψ s = fmPot C.padded s.logical.F (C.active s.removed) by
      simp [ψ, cmgMaskedPot, CMGSparseState.logical, hbal]]
    by_contra hnot
    have hpot : fmPot C.padded s.logical.F (C.active s.removed) ≤ cmgZeta n := (lt_of_not_ge hnot).le
    exact hb ⟨hdet, hstate.1.logical.success_of_potential hstate.2 hpot (cmgZeta_small n)⟩
  calc
    _ ≤ (law.probability C.T (fun xs => cmgZeta n ≤ ψ (process.run xs s₀)) : ℝ) := by
      exact_mod_cast law.probability_mono C.T hbad
    _ ≤ ((1 - κ) ^ C.T * ψ s₀ + C.T * e) / cmgZeta n := ht
    _ ≤ δ := by
      rw [div_le_iff₀ (cmgZeta_pos n)]
      have h₁ := cmgRounded_initial_slack C hδ hδ1 hT
      change (1 - κ) ^ C.T * ψ s₀ ≤ (3 / 4 : ℝ) * (cmgZeta n * δ) at h₁
      have h₂ : C.T * e ≤ cmgZeta n * δ / 4 := herr
      linarith

-- Sketch: Transport the finite-law bound to the original random tape
-- PMF. This allows all later hierarchy failure budgets to stay fixed.
theorem cmgRoundedTape_almost (round : ℝ → ℝ) (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGScalarOracle C p) {τ δ : ℝ} (hτ : 0 ≤ τ)
    (hr : ∀ x, |round x - x| ≤ τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T)
    (herr : (C.T : ℝ) * (4 * ((C.T : ℝ) * τ) ^ 2 * C.volume C.A) ≤ cmgZeta n * δ / 4) :
    Almost (cmgTape C) (fun xs => CMGResult C
      ((cmgRoundedProcess round C p oracle).run xs (CMGSparseState.initial C)).removed)
      (ENNReal.ofReal δ) :=
  tapePMF_almost _ _ _ (cmgRounded_failure_le round C p oracle hτ hr hδ hδ1 hT herr)

end BlockFlow.Approx
