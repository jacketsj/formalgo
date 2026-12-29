import BlockFlow.Impl.Level.RationalConcreteEnvelope
import BlockFlow.Impl.Level.CountsWork

/-! The hierarchy envelope also covers the public powers needed
before the local numerical solver starts: the risk ratio used to
obtain the level count, and the exact projection grid. -/
namespace BlockFlow.Impl.Level

open Engine BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy

theorem roundRatioBits_le_roundBound (B r : Nat) :
    2+Nat.clog 2 (B+1)*(r+6) ≤ roundBound B r := by
  let L := logCount B
  have hL : 1 ≤ L := logCount_pos B
  have h1 := Nat.mul_le_mul_left (Nat.clog 2 (B+1)) (show r+6 ≤ r+8 by omega)
  have h2 : 2 ≤ r+8 := by omega
  have h3 : 2+Nat.clog 2 (B+1)*(r+6) ≤ (r+8)*L := calc
    _ ≤ r+8+Nat.clog 2 (B+1)*(r+8) := by omega
    _ = _ := by unfold L logCount; ring
  have hsq : L ≤ L^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left L hL
  have ht : (r+8)*L ≤ roundBound B r := by
    unfold roundBound
    calc
      _ ≤ (r+8)*L^2 := Nat.mul_le_mul_left _ hsq
      _ ≤ 829440*(r+8)*L^2 := by
        rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by decide)
  exact h3.trans ht

theorem roundRatioBits_le_hierarchy (B r q : Nat) :
    2+Nat.clog 2 (B+1)*(r+6) ≤ hierarchyWidthPolynomial B r q := by
  have h1 := roundRatioBits_le_roundBound B r
  have hb : roundBound B r ≤ beforeFairBits B r q := by unfold beforeFairBits; omega
  have h2 : beforeFairBits B r q ≤ publicNodeBits B r q := by
    unfold publicNodeBits fairInputBits
    omega
  have h3 : publicNodeBits B r q ≤ hierarchyWidthPolynomial B r q := by
    unfold hierarchyWidthPolynomial
    have h := Nat.mul_le_mul_left (4000000*publicNodeBits B r q)
      (show 1 ≤ roundBound B r+1 by omega)
    rw [Nat.mul_one] at h
    omega
  exact h1.trans (hb.trans (h2.trans h3))

theorem projectionBits_le_hierarchy (B r q : Nat) :
    gridWidthPolynomial B r ≤ hierarchyWidthPolynomial B r q := by
  have hb : gridWidthPolynomial B r ≤ beforeFairBits B r q := by unfold beforeFairBits; omega
  have h2 : beforeFairBits B r q ≤ publicNodeBits B r q := by
    unfold publicNodeBits fairInputBits
    omega
  have h3 : publicNodeBits B r q ≤ hierarchyWidthPolynomial B r q := by
    unfold hierarchyWidthPolynomial
    have h := Nat.mul_le_mul_left (4000000*publicNodeBits B r q)
      (show 1 ≤ roundBound B r+1 by omega)
    rw [Nat.mul_one] at h
    omega
  exact hb.trans (h2.trans h3)

end BlockFlow.Impl.Level
