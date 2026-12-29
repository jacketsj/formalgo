import BlockFlow.Gen.Dyadic
import BlockFlow.Rbcd.Budget.Stopping

/-!
# L4: precision for both sources of error in one trial

Paper §5.2, "Stopping", with the two-level sampler of G14 and the
perturbation term of R5i kept separate. Both errors receive the same
allowance. The draw alphabet is a power of two, including the case
where one possible value suffices. D depends only on known bounds.
-/

namespace BlockFlow.Rbcd.Budget

open BlockFlow.Gen

/-- The K+1 denominator also covers an empty trial. -/
noncomputable def allowance (ζ : ℝ) (K : ℕ) : ℝ := ζ / (64 * (K + 1))

/-- Permissible one-norm error in the block response for perturbation constant Λ. -/
noncomputable def localError (ζ : ℝ) (K : ℕ) (Λ : ℝ) : ℝ := allowance ζ K / (1 + Λ)

/-- A uniform numerator for the sampling error, including the two
factors from D+1 ≤ 2D and from the squared movement bound. -/
def numerator (U : ℝ) (p q Lc : ℕ) : ℝ :=
  4 * (Lc + 2) * (p + q : ℝ) * (2048 * U) ^ 2

/-- Number of fair bits for **each** coordinate of one pair of draws. -/
noncomputable def drawBits (U ζ : ℝ) (p q Lc K : ℕ) : ℕ :=
  scaleBits (numerator U p q Lc / allowance ζ K)

-- Sketch: The allowance and both denominators are strictly positive.
theorem localError_pos {ζ Λ : ℝ} (hζ : 0 < ζ) (hΛ : 0 ≤ Λ) (K : ℕ) :
    0 < localError ζ K Λ := by
  unfold localError allowance
  positivity

-- Sketch: Rounding up the ratio to a power of two pays the numerator.
theorem draws_suffice {U ζ : ℝ} (hζ : 0 < ζ) (p q Lc K : ℕ) :
    numerator U p q Lc / (2 ^ drawBits U ζ p q Lc K : ℝ) ≤ allowance ζ K := by
  have ha : 0 < allowance ζ K := by unfold allowance; positivity
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ ha]
  exact le_dyadicScale _

-- Sketch: Use D+1 ≤ 2D and the norm and dimension bounds before
-- dividing by D². Keep p and q separate from the growth bound U.
theorem sampling_le {U norm dim : ℝ} (hU : 0 ≤ U) (hn : norm ≤ U) (hn0 : 0 ≤ norm)
    (hd : dim ≤ U) (hd0 : 0 ≤ dim) {D : ℕ} (hD : 0 < D) (p q Lc : ℕ) :
    ((D + 1 : ℝ) * (Lc + 2) * (p + q : ℝ) / (D : ℝ) ^ 2) *
      (2 * (norm + 7 * (dim + cutoff U)) ^ 2) ≤ numerator U p q Lc / D := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hscale : norm + 7 * (dim + cutoff U) ≤ 2048 * U := by unfold cutoff; linarith
  have hsq := pow_le_pow_left₀ (by unfold cutoff; positivity) hscale 2
  calc
    _ ≤ (2 * D * (Lc + 2) * (p + q : ℝ) / (D : ℝ) ^ 2) * (2 * (2048 * U) ^ 2) := by
      gcongr
      linarith
    _ = numerator U p q Lc / D := by
      unfold numerator
      field_simp
      ring

-- Sketch: Allocate ζ/(64(K+1)) to each source of drift and sum over K steps.
theorem drift_le {ζ Λ ε e : ℝ} (hζ : 0 < ζ) (hΛ : 0 ≤ Λ) {K : ℕ}
    (hsample : e ≤ allowance ζ K) (hε : ε ≤ localError ζ K Λ) :
    K * (e + Λ * ε) ≤ ζ / 32 := by
  have ha : 0 < allowance ζ K := by unfold allowance; positivity
  have hresp : Λ * ε ≤ allowance ζ K := by
    calc
      _ ≤ Λ * localError ζ K Λ := mul_le_mul_of_nonneg_left hε hΛ
      _ ≤ (1 + Λ) * localError ζ K Λ :=
        mul_le_mul_of_nonneg_right (by linarith) (localError_pos hζ hΛ K).le
      _ = allowance ζ K := mul_div_cancel₀ _ (by positivity : 1 + Λ ≠ 0)
  calc
    _ ≤ (K : ℝ) * (allowance ζ K + allowance ζ K) :=
      mul_le_mul_of_nonneg_left (add_le_add hsample hresp) (Nat.cast_nonneg _)
    _ ≤ (K + 1 : ℝ) * (allowance ζ K + allowance ζ K) := by gcongr; linarith
    _ = ζ / 32 := by unfold allowance; field_simp; ring

end BlockFlow.Rbcd.Budget
