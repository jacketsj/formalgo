import BlockFlow.Impl.Level.NodeBudget
import BlockFlow.Approx.Level.AuxBoundsResponses

/-!
# Polynomial-logarithmic scalar and sign-tape envelope

The local sparse fair method uses the public outer and MWU counts.
Substituting their explicit polynomial-logarithmic estimates,
and the public game-round and recursion-depth estimates, gives
one common coefficient multiplying the original incidence size.
-/

namespace BlockFlow.Impl.Level

open BlockFlow.Approx.Level

/-- Polynomial expression dominating the public fair response count. -/
def responsePolynomial (B r : ℕ) : ℕ :=
  (729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2) * (r + 8) ^ 31 * logCount B ^ 74 +
    (16 * 72 ^ 2 * auxQualityCoeff ^ 2) * (r + 8) ^ 24 * logCount B ^ 64

/-- Polynomial expression dominating the per-unit sparse-pair fee. -/
def pairPolynomial (B r : ℕ) : ℕ :=
  64 * (729 * (r + 8) * logCount B + 2 * logCount B + 1) +
    (729 * (r + 8) * logCount B + 2 * logCount B + responsePolynomial B r) *
      (64 * logCount B)

-- Sketch: Substitute the polynomial bounds on the two response
-- multiplicities into the factored sparse-pair fee.
theorem pairUnit_le_poly (B r : ℕ) : pairUnit B r ≤ pairPolynomial B r := by
  unfold pairUnit BlockFlow.Impl.Fair.sparsePairFee pairPolynomial
  simp only [Nat.zero_add, Nat.mul_one]
  have h1 := fairCallsBound_monomial B r
  have h2 : fairResponsesBound B r ≤ responsePolynomial B r := fairResponsesBound_polylog B r
  gcongr

/-- Uniform polynomial coefficient for one concrete hierarchy node.
All occurrences of the round count are replaced by its upper bound. -/
def nodePolynomial (B r : ℕ) : ℕ :=
  32 + roundBound B r + 4 * pairPolynomial B r +
    roundBound B r * (48 + 16 * roundBound B r + 40 * logCount B + 4 * pairPolynomial B r)

-- Sketch: The explicit node coefficient has only nonnegative
-- terms. Enlarge its rounds and its per-pair coefficient.
theorem nodeUnit_le_poly (B r T : ℕ) (hT : T ≤ roundBound B r) :
    nodeUnit B r T ≤ nodePolynomial B r := by
  unfold nodeUnit nodePolynomial
  have hf := pairUnit_le_poly B r
  gcongr

/-- Final polynomial coefficient for one represented level. -/
def levelPolynomial (B r : ℕ) : ℕ :=
  2 * nodePolynomial B r * (3 * depthBound B r + 2)

-- Sketch: Enlarge the rounds and depth by their public estimates,
-- then factor out the root incidence size plus one.
theorem levelBudget_le_poly (B r T depth w : ℕ)
    (hT : T ≤ roundBound B r) (hd : depth ≤ depthBound B r) :
    2 * nodeUnit B r T * (1 + (3 * depth + 1) * w) ≤
      levelPolynomial B r * (1 + w) := by
  have hf := nodeUnit_le_poly B r T hT
  unfold levelPolynomial
  calc
    _ ≤ 2 * nodePolynomial B r * (1 + (3 * depthBound B r + 1) * w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (by gcongr)
    _ ≤ 2 * nodePolynomial B r * ((3 * depthBound B r + 2) * (1 + w)) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_add]
      have hh : 3 * depthBound B r + 1 ≤ 3 * depthBound B r + 2 := by omega
      have hw := Nat.mul_le_mul_right w hh
      omega
    _ = _ := by ring

end BlockFlow.Impl.Level
