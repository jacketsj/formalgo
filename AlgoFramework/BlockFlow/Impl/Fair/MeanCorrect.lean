import BlockFlow.Impl.Fair.Mean

/-!
# Directed reply after the explicit MWU allowance

A sufficient response count pays for the initial logarithmic row
mass even if the chosen count exceeds the minimum mathematical
budget. Averaging the fitted actions converts this logarithmic
payoff estimate to the prescribed absolute cut accuracy.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords BlockFlow.Gen Finset

variable {n m L : ℕ} (G : Digraph n m) (d : RowData n m L)
variable (u : BoxData ℝ m) (b : Fin n → ℝ) (caps : Fin L → Fin m → ℝ)

-- Sketch: Unit initial signed weights have total mass equal to the
-- number of signed rows. The allowed count covers its logarithm.
-- A fitted list of K actions therefore has normalized average gain
-- at most three times the learning rate, yielding the row tolerances.
theorem solveWeightsM_correct (hd : d.WellFormed G) {c : Fin m → ℝ}
    (hu : u.model.Valid c) (hb : ZeroSum b) (hcap : ∀ i e, u.model.width e ≤ caps i e)
    (hL : 0 < L) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (K : ℕ)
    (hK : Weights.rounds (L * 2) (η / 36) ≤ K) :
    RoutingAnswer G b u.model (d.model caps) η (replyModel
      (evalExact (solveWeightsM G d d.members u b 0 1 (η / 36) (rowInv G b d caps) K))) := by
  let ρ := η / 36
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 2 := by dsimp [ρ]; linarith
  let w : Fin L → ℝ × ℝ := fun _ => (1, 1)
  have hw : ∀ i, signed w i = 1 := by intro i; simp [signed, w]
  have hmass : ∑ i, signed w i ≤ (L * 2 : ℕ) := by simp [hw]
  have hr := runWeightsM_correct G d u b caps hd hu hb hcap hρ hρ1 K w
    (fun i => by rw [hw]; norm_num) hmass
  have hKpos : 0 < K := (Weights.rounds_pos (L * 2) hρ).trans_le hK
  have hlog : Real.log (L * 2 : ℕ) ≤ (K : ℝ) * ρ ^ 2 :=
    (Weights.rounds_budget (L * 2) (by positivity) hρ).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) (sq_nonneg _))
  unfold solveWeightsM
  rw [evalExact_bind]
  let out := evalExact (runWeightsM G d d.members u b 0 1 ρ (rowInv G b d caps) K w)
  have hr' := hr
  change (rowGame G b u.model (d.model caps)).Result ρ u.model.Fits (Violation G b u.model)
    (L * 2 : ℕ) K (signed w) (decodeWeights out) at hr'
  cases he : out with
  | inl S =>
    erw [show evalExact (runWeightsM G d d.members u b 0 1 ρ (rowInv G b d caps) K w) = .inl S from he]
    rw [he] at hr'
    exact hr'
  | inr xs =>
    erw [show evalExact (runWeightsM G d d.members u b 0 1 ρ (rowInv G b d caps) K w) = .inr xs from he]
    rw [he] at hr'
    obtain ⟨hlen, hfits, hgain⟩ := hr'
    change xs.length = K at hlen
    have hn : 0 < xs.length := hlen.symm ▸ hKpos
    have hf := Box.fits_mean xs hfits hn
    rw [evalExact_bind, meanM_eval]
    change u.model.Fits (meanFlow xs) ∧ ∀ i, Accurate G b (meanFlow xs) (caps i) (d.model caps i).cut η
    refine ⟨hf, fun i => (d.model caps i).accurate_of_gain G b hu hf (hcap i) hη hη1 ?_⟩
    intro sign
    have hg := hgain (i, sign)
    rw [hw, Real.log_one, zero_add] at hg
    have hsum : (xs.map (fun f => (d.model caps i).gain G b f sign)).sum ≤ (K : ℝ) * (3 * ρ) := by
      apply le_of_mul_le_mul_left _ hρ
      change ρ * (xs.map (fun f => (d.model caps i).gain G b f sign)).sum ≤ _
      change ρ * (xs.map (fun f => (d.model caps i).gain G b f sign)).sum ≤
        Real.log (L * 2 : ℕ) + (K : ℝ) * (2 * ρ ^ 2) at hg
      nlinarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (xs.length : ℝ))
    rw [Row.gain_mean _ _ _ _ hn, hlen]
    have hrate : 3 * ρ = η / 12 := by dsimp [ρ]; ring
    rw [hrate] at hsum
    exact hsum

end BlockFlow.Impl.Fair
