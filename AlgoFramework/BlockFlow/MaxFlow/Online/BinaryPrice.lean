import BlockFlow.MaxFlow.Online.Binary

/-!
# Uniform scalar and fair-bit price

The numerical service's trial draws cost one extra factor of the
input bit length. The number of hierarchy and parameter calls is
unchanged. The estimate holds on every path through the open method.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

/-- Coefficient of the per-call randomness allowance. -/
def randomnessFactor (a k : ℕ) := 4 * k * (2 * (34 * cutDegree a + 1272))

-- Sketch: Bound the represented dimension by the original edge
-- count and the stored bit length by the input statistic.
theorem normalized_binaryLimit (a k : ℕ) :
    P.normalized.binaryLimit a k ≤ randomnessFactor a k * (P.m + 1) * P.inputBits ^ 28 := by
  have hn : P.normalized.n + P.normalized.m + 2 ≤ 4 * (P.m + 1) := by
    change P.normalized.n + P.m + 2 ≤ _
    have := P.normalized_size
    omega
  have hb := P.normalized_bits
  simp only [binaryLimit, P.normalized.bitsPlan_eq _ P.normalized.capacities_eq,
    dispatchFee, pairBits]
  calc
    _ ≤ k * (4 * (P.m + 1)) * P.inputBits ^ 27 *
        (2 * ((34 * cutDegree a + 1272) * P.inputBits)) := by gcongr
    _ = _ := by unfold randomnessFactor; ring

/-- Universal constant for the two kinds of numerical questions. -/
def binaryFactor (a k : ℕ) :=
  30000 * (k + 8000) + 7480 * randomnessFactor (a + 2) k

-- Sketch: Distribute the extra binary allowance over all numerical
-- requests and combine the two powers of the public bit length.
theorem binaryM_within {V : Type} [Inhabited V] (a hCost k c u : ℕ) :
    (binaryM (V := V) a hCost k (Check.graph P)).Within (fee hCost c u)
      (binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 + 7480 * P.inputBits ^ 3 * (c + u)) := by
  have h : 1 ≤ P.inputBits := by unfold inputBits; omega
  have hb := P.normalized_binaryLimit (a + 2) k
  apply (P.binaryM_priced a hCost k c u).mono
  calc
    _ ≤ 30000 * (k + 8000) * (P.m + 1) * P.inputBits ^ 31 +
        7480 * P.inputBits ^ 3 *
          (c + (u + randomnessFactor (a + 2) k * (P.m + 1) * P.inputBits ^ 28)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide)))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_left hb _) _))
    _ = _ := by unfold binaryFactor; ring

end BlockFlow.MaxFlow.Input
