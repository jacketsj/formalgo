import BlockFlow.Approx.Level.Scale
import BlockFlow.Ipm.Driver.BoundedOracle

/-!
# I1: rebuild the hierarchy at each trimmed split weighting

Paper §§4–6. The flow and slack coordinates of every trimmed point
lie in [B⁻²⁵,B¹⁰] for the dyadic scale B. Multiplying them by B²⁵
puts them in [1,B³⁵]. Use this same envelope for every action.
-/

namespace BlockFlow.Ipm.Driver

open Engine BlockFlow.Approx.Level BlockFlow.Gen BlockFlow.Ipm.PriceRep
open scoped ENNReal

variable {I : BlockInstance} {R : ℝ}

/-- A common integer bound for scaled weights and split graph size. -/
noncomputable def cutSize (R : ℝ) : ℕ := 2 ^ (35 * scaleBits R)

-- Sketch: The two descriptions coincide by the dyadic power identity.
theorem cutSize_eq (R : ℝ) : (cutSize R : ℝ) = dyadicScale R ^ 35 := by
  rw [dyadicScale_pow, cutSize, Nat.cast_pow, Nat.cast_ofNat]

-- Sketch: A square of the dyadic scale already dominates twice R.
theorem cutSize_ge (hR : 2 ≤ R) : 2 * R ≤ (cutSize R : ℝ) := by
  have hu := le_dyadicScale R
  have hB := hR.trans hu
  rw [cutSize_eq]
  calc
    _ ≤ dyadicScale R * dyadicScale R :=
      mul_le_mul hB hu (by linarith) (by linarith)
    _ = dyadicScale R ^ 2 := (sq _).symm
    _ ≤ dyadicScale R ^ 35 := pow_le_pow_right₀ (by linarith) (by decide)

-- Sketch: Each split edge reads one coordinate, either flow or
-- slack, so the trimmed coordinate bounds hold on every edge.
theorem InRange.split {X : I.Coord → ℝ} (hx : InRange I R X) (e : Fin (I.m + I.m)) :
    1 / dyadicScale R ^ 25 ≤ splitWeights I X e ∧
      splitWeights I X e ≤ dyadicScale R ^ 10 := by
  cases e using Fin.addCases with
  | left e => simpa only [splitWeights, Fin.addCases_left, BlockInstance.flowOf] using hx (.inl e)
  | right e =>
    simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
    exact hx (.inr (.inl e))

-- Sketch: Bound both graph dimensions by twice the input size.
-- The scale cancels the reciprocal lower bound and multiplies
-- the upper bound by the corresponding power.
theorem InRange.envelope {X : I.Coord → ℝ} (hx : InRange I R X)
    (hR : 2 ≤ R) (hs : (I.n + I.m : ℝ) ≤ R) :
    Envelope (splitWeights I X) (I.n + I.m) (cutSize R) (dyadicScale R ^ 25) := by
  have hb : 0 < dyadicScale R := lt_of_lt_of_le (by linarith) (le_dyadicScale R)
  have hg := cutSize_ge hR
  refine ⟨by positivity, by unfold cutSize; exact Nat.one_le_pow _ _ (by decide), ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : (I.n : ℝ) + I.m ≤ cutSize R)
  · exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) I.n] :
      (I.m : ℝ) + I.m ≤ cutSize R)
  · intro e
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hx.split e).1
  · intro e
    have h := mul_le_mul_of_nonneg_left (hx.split e).2 (by positivity : 0 ≤ dyadicScale R ^ 25)
    rw [← pow_add] at h
    rw [cutSize_eq]
    exact h.trans (le_add_of_nonneg_right zero_le_one)

end BlockFlow.Ipm.Driver
