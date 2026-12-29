import BlockFlow.Impl.Projection.RationalUpdateBound

/-!
# Width across the complete rounded replay

Every historical matching has the same deterministic node grid
and bounded record count. After each update the coordinate grid
resets to its public value. Even without stochastic success or
row-mass correctness, a fixed growth allowance per matching adds
only a linear number of bits in the history length.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx

variable {n D E F L M R T : ℕ}

/-- Uniform magnitude bound for every replay coordinate. -/
def historyMass (D L M R T : ℕ) : ℕ := replayGrowth D L M R ^ T

/-- Uniform scalar query width for the history. -/
def historyWidth (D E F L M R T : ℕ) : ℕ :=
  gridWidth (replayGrid D E F) (replayMass L M R * historyMass D L M R T)

-- Sketch: Initialize with exact signs. At the j-th matching
-- every output coordinate has common grid F and magnitude at most
-- growth^j. Widen each update's query width to the common T-step
-- envelope before applying the counted fold.
theorem normalizedReplay_bound (d : Fin n → ℚ) (history : List (List (Edge ℚ n)))
    (σ : Fin n → Bool) (hd : ∀ i, GridBound D L (d i))
    (he : ∀ es ∈ history, ∀ e ∈ es, GridBound E M e.amount)
    (hlen : ∀ es ∈ history, es.length ≤ R) (hT : history.length ≤ T)
    (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) :
    WidthBounded (historyWidth D E F L M R T)
      (normalizedReplayM (fun a => pure (gridFloorRat F a)) d history σ)
      (fun out => ∀ v, GridBound F (historyMass D L M R T) (out v)) := by
  let A := replayGrid D E F
  let G := replayGrowth D L M R
  let Q := replayMass L M R
  have hG : 1 ≤ G := by unfold G replayGrowth; omega
  have hQ : 1 ≤ Q := by unfold Q replayMass; omega
  have hA : 0 < A := by unfold A replayGrid; positivity
  have hFA : F ∣ A := by unfold A replayGrid; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hK : 1 ≤ Q * G^T := Nat.mul_pos hQ (Nat.pow_pos hG)
  unfold normalizedReplayM historyWidth historyMass
  have hsign (v : Fin n) : GridBound F 1 (if σ v then 1 else -1) := by
    cases σ v
    · exact (GridBound.one F).neg
    · exact GridBound.one F
  refine (RatBounded.gather (post := GridBound F 1) (by exact GridBound.zero F 1)
    (fun v => (widthBounded_ask _ (.const (if σ v then 1 else -1))
      (gridWidth_of ((hsign v).mono hFA hK) hA) rfl).mono
      (fun _ h => h.symm ▸ hsign v))).bind fun seed hs => ?_
  have hr := RatBounded.foldCount_mem (P := OpWidth (gridWidth A (Q*G^T)))
    (inv := fun j (z : Fin n → ℚ) => ∀ i, GridBound F (G^j) (z i))
    T 0 history (by simpa using hT)
    (fun j hj z es hes hz =>
      ((normalizedUpdate_bound d z es hd hz (he es hes) (hlen es hes) hD hE hF
        (Nat.pow_pos hG)).widen (gridWidth_le le_rfl
        (Nat.mul_le_mul_left Q (Nat.pow_le_pow_right hG hj.le)))).mono
        (fun out ho i => by simpa only [pow_succ, Nat.mul_comm] using ho i))
    (a := seed) (by simpa using hs)
  exact hr.mono fun out ho i => (ho i).mono dvd_rfl (by
    simpa using Nat.pow_le_pow_right hG hT)

end BlockFlow.Impl.Projection
