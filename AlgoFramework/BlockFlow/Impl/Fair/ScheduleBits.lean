import BlockFlow.Impl.Fair.HierarchySchedule

/-!
# Integer magnitudes of the public fair schedule

The structural iteration counters and the inverse accuracies are
polynomial in the logarithmic hierarchy size and the risk exponent.
A common binary-word bound suffices for all three public counters.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Approx.Level

/-- A common coefficient for the count monomial. -/
def fairCountCoeff : ℕ :=
  729 + (729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2) +
    (16 * 72 ^ 2 * auxQualityCoeff ^ 2)

/-- The shared response-count polynomial is absorbed into one
monomial with the larger exponents. -/
-- Sketch: Both bases are positive, so enlarging the powers in the
-- symmetric correction term preserves its inequality.
theorem fairResponsesBound_common (B r : ℕ) :
    fairResponsesBound B r ≤ fairCountCoeff * (r + 8) ^ 31 * logCount B ^ 74 := by
  let A := 729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2
  let C := 16 * 72 ^ 2 * auxQualityCoeff ^ 2
  let R := r + 8
  let J := logCount B
  have hR : 1 ≤ R := by omega
  have hJ : 1 ≤ J := logCount_pos B
  have hr := Nat.pow_le_pow_right hR (show 24 ≤ 31 by decide)
  have hj := Nat.pow_le_pow_right hJ (show 64 ≤ 74 by decide)
  have h := fairResponsesBound_polylog B r
  change fairResponsesBound B r ≤ A * R ^ 31 * J ^ 74 + C * R ^ 24 * J ^ 64 at h
  calc
    _ ≤ A * R ^ 31 * J ^ 74 + C * R ^ 24 * J ^ 64 := h
    _ ≤ A * R ^ 31 * J ^ 74 + C * R ^ 31 * J ^ 74 :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left C hr) hj) _
    _ = (A + C) * R ^ 31 * J ^ 74 := by ring
    _ ≤ fairCountCoeff * R ^ 31 * J ^ 74 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show A + C ≤ fairCountCoeff by unfold fairCountCoeff A C; omega))

/-- Every actual public schedule counter has one common natural
number magnitude envelope. -/
-- Sketch: The total response count bounds either of its phase
-- counters since each phase's coefficient is at least one.
-- The outer counter itself has the smaller monomial bound.
theorem publicCounts_common (B r : ℕ) :
    let bound := fairCountCoeff * (r + 8) ^ 31 * logCount B ^ 74
    (publicCounts B r).outer ≤ bound ∧
      (publicCounts B r).residual ≤ bound ∧ (publicCounts B r).correction ≤ bound := by
  let R := r + 8
  let J := logCount B
  have hR : 1 ≤ R := by omega
  have hJ : 1 ≤ J := logCount_pos B
  have hn : 1 ≤ fairCallsBound B r := by unfold fairCallsBound; omega
  have hres : residualMWUBound B r ≤ fairResponsesBound B r := by
    have hm := Nat.mul_le_mul_right (residualMWUBound B r) hn
    unfold fairResponsesBound
    omega
  have hcor : correctionMWUBound B r ≤ fairResponsesBound B r := by
    have hm := Nat.mul_le_mul_right (correctionMWUBound B r)
      (show 1 ≤ 2 * logCount B by omega)
    unfold fairResponsesBound
    omega
  refine ⟨?_, hres.trans (fairResponsesBound_common B r),
    hcor.trans (fairResponsesBound_common B r)⟩
  change fairCallsBound B r ≤ fairCountCoeff * R ^ 31 * J ^ 74
  have hr : R ≤ R ^ 31 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hR (show 1 ≤ 31 by decide)
  have hj : J ≤ J ^ 74 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hJ (show 1 ≤ 74 by decide)
  exact (fairCallsBound_monomial B r).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (show 729 ≤ fairCountCoeff by unfold fairCountCoeff; omega) hr) hj)

/-- One binary-word bound including the leading-bit allowance. -/
def fairCountBits (B r : ℕ) : ℕ :=
  1 + Nat.clog 2 fairCountCoeff + 31 * Nat.clog 2 (r + 8) +
    74 * Nat.clog 2 (logCount B)

/-- Every public count fits the corresponding binary word.
This bound uses only the logarithms of the public structural quantities. -/
-- Sketch: Bound each monomial factor by a power of two and
-- distribute powers across the product; the extra leading bit
-- makes the inequality strict.
theorem publicCounts_bits (B r : ℕ) :
    let bits := fairCountBits B r
    (publicCounts B r).outer < 2 ^ bits ∧
      (publicCounts B r).residual < 2 ^ bits ∧ (publicCounts B r).correction < 2 ^ bits := by
  let R := r + 8
  let J := logCount B
  have hc := Nat.le_pow_clog (by decide : 1 < 2) fairCountCoeff
  have hr := Nat.le_pow_clog (by decide : 1 < 2) R
  have hj := Nat.le_pow_clog (by decide : 1 < 2) J
  have hm : fairCountCoeff * R ^ 31 * J ^ 74 ≤
      2 ^ (Nat.clog 2 fairCountCoeff + 31 * Nat.clog 2 R + 74 * Nat.clog 2 J) := by
    calc
      _ ≤ 2 ^ Nat.clog 2 fairCountCoeff * (2 ^ Nat.clog 2 R) ^ 31 *
          (2 ^ Nat.clog 2 J) ^ 74 :=
        Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_left hr _))
          (Nat.pow_le_pow_left hj _)
      _ = _ := by rw [← pow_mul, ← pow_mul]; simp only [pow_add]; rw [Nat.mul_comm 31, Nat.mul_comm 74]
  have hs : fairCountCoeff * R ^ 31 * J ^ 74 < 2 ^ fairCountBits B r := by
    refine hm.trans_lt ?_
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    unfold fairCountBits R J
    omega
  obtain ⟨ho, hr', hc'⟩ := publicCounts_common B r
  exact ⟨ho.trans_lt hs, hr'.trans_lt hs, hc'.trans_lt hs⟩

/-- The actual charged schedule returns counters satisfying
the same binary magnitude bound. -/
-- Sketch: Substitute its proved value, then use the common bit theorem.
theorem hierarchyCountsPlan_bits (B r : ℕ) :
    let bits := fairCountBits B r
    (hierarchyCountsPlan B r).value.outer < 2 ^ bits ∧
      (hierarchyCountsPlan B r).value.residual < 2 ^ bits ∧
      (hierarchyCountsPlan B r).value.correction < 2 ^ bits := by
  rw [hierarchyCountsPlan_value]
  exact publicCounts_bits B r

end BlockFlow.Impl.Fair
