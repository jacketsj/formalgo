import BlockFlow.Impl.Level.RationalConcreteEnvelope
import BlockFlow.Impl.CMGPrep.RationalRawBound

/-! Public exponent arithmetic for the local raw matching mass.
These inequalities depend only on the source numerical envelopes. -/
namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGGame BlockFlow.Impl.CMGPrep
open BlockFlow.Approx.Level BlockFlow.Impl.Fair

def rawMassBits (B r q : Nat) :=
  rawScaleBits (beforeFairBits B r q)+Trace.fairMassBits (fairInputBits B r q) (publicCounts B r)

theorem rawMassBits_le_node (B r q : Nat) : rawMassBits B r q ≤ publicNodeBits B r q := by
  have h : 2 ≤ beforeFairBits B r q := by unfold beforeFairBits; omega
  unfold rawMassBits rawScaleBits publicNodeBits fairInputBits
  omega

theorem rawMass_source (B r q : Nat) :
    2^(rawMassBits B r q)=rawMass (beforeFairBits B r q)
      (2^(Trace.fairMassBits (fairInputBits B r q) (publicCounts B r))) := by
  unfold rawMassBits rawMass
  rw [pow_add]

theorem node_le_hierarchy (B r q : Nat) : publicNodeBits B r q ≤ hierarchyWidthPolynomial B r q := by
  unfold hierarchyWidthPolynomial
  have h := Nat.mul_le_mul_left (4000000*publicNodeBits B r q)
    (show 1 ≤ roundBound B r+1 by omega)
  rw [Nat.mul_one] at h
  omega

theorem rawMassBits_le_hierarchy (B r q : Nat) : rawMassBits B r q ≤ hierarchyWidthPolynomial B r q :=
  (rawMassBits_le_node B r q).trans (node_le_hierarchy B r q)

end BlockFlow.Impl.Level
