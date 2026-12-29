import BlockFlow.Impl.Level.RationalConcreteEnvelope

/-!
# Monotonicity of public rational width envelopes

Increasing only the input bit parameter widens the fair capacity,
routing, output and rounded replay envelopes. The public graph
schedule and overlap remain fixed.
-/

namespace BlockFlow.Impl.Fair.Trace

-- Sketch: Route width is a natural expression of nonnegative
-- sums and products, monotone in the four numeric bit envelopes.
theorem routeBits_mono {d d' l l' w w' v v' r K : ℕ}
    (hd : d ≤ d') (hl : l ≤ l') (hw : w ≤ w') (hv : v ≤ v') :
    routeBits d l w v r K ≤ routeBits d' l' w' v' r K := by
  unfold routeBits weightBits responseBits paramBits inverseBits growth errBits
  gcongr

-- Sketch: The magnitude exponent's squared positive bit bound
-- and fixed outer call count are monotone.
theorem fairMassBits_mono {w v : ℕ} (h : w ≤ v) (a : FairCounts) :
    fairMassBits w a ≤ fairMassBits v a := by
  unfold fairMassBits
  gcongr

-- Sketch: Both actual routing bounds receive widened input
-- and magnitude bit parameters.
theorem fairBits_mono {w v : ℕ} (h : w ≤ v) (r : ℕ) (a : FairCounts) :
    fairBits w r a ≤ fairBits v r a := by
  unfold fairBits
  dsimp only
  have hm := fairMassBits_mono h a
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 4 hm) le_rfl) (routeBits_mono hm h hm hm))
    (routeBits_mono hm h hm hm)

end BlockFlow.Impl.Fair.Trace

namespace BlockFlow.Impl.Level

open BlockFlow.Impl.Fair

-- Sketch: All other before-fair terms are fixed.
theorem beforeFairBits_mono (B r : ℕ) {q q' : ℕ} (h : q ≤ q') :
    beforeFairBits B r q ≤ beforeFairBits B r q' := by
  unfold beforeFairBits
  omega

-- Sketch: Multiply the widened bit bound by twenty.
theorem fairInputBits_mono (B r : ℕ) {q q' : ℕ} (h : q ≤ q') :
    fairInputBits B r q ≤ fairInputBits B r q' :=
  Nat.mul_le_mul_left _ (beforeFairBits_mono B r h)

-- Sketch: Widen the public parameter through each output and
-- trace width expression, and multiply by the fixed round count.
theorem hierarchyWidth_mono (B r : ℕ) {q q' : ℕ} (h : q ≤ q') :
    hierarchyWidthPolynomial B r q ≤ hierarchyWidthPolynomial B r q' := by
  have hi := fairInputBits_mono B r h
  have hf := Trace.fairBits_mono hi (fairOverlap B) (publicCounts B r)
  have hm := Trace.fairMassBits_mono hi (publicCounts B r)
  have ho : publicFairOutputBits B r q ≤ publicFairOutputBits B r q' := by
    unfold publicFairOutputBits
    dsimp only
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hi 1))) (Nat.add_le_add_right hi 5))
        (Nat.mul_le_mul (Nat.add_le_add_left hi 1) hi))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hi) 26)
  unfold hierarchyWidthPolynomial publicNodeBits publicFairBits
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hi hf) ho) hm))

end BlockFlow.Impl.Level
