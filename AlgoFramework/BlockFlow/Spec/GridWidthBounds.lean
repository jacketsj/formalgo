import BlockFlow.Spec.GridScan
import BlockFlow.Gen.RatWidthOps

/-!
# Explicit bit-envelope arithmetic

Products of power-bounded natural quantities add their bit counts.
A declared common-grid width therefore has a direct bound in terms
of the two power envelopes.
-/

namespace BlockFlow.Spec

open BlockFlow.Gen

-- Sketch: The defining ceiling logarithms are bounded by the
-- supplied exponents.
theorem gridWidth_le_bits {D M d m : ℕ} (hD : D ≤ 2^d) (hM : M ≤ 2^m) :
    gridWidth D M ≤ d+m+1 := by
  unfold gridWidth
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.clog_le_of_le_pow hD)
    (Nat.clog_le_of_le_pow hM)) 1

-- Sketch: Multiply the two power bounds and add exponents.
theorem bits_mul_le {a b k l : ℕ} (ha : a ≤ 2^k) (hb : b ≤ 2^l) :
    a*b ≤ 2^(k+l) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

-- Sketch: Both quantities fit the greater power, and one more
-- bit covers their sum.
theorem bits_add_le {a b k l : ℕ} (ha : a ≤ 2^k) (hb : b ≤ 2^l) :
    a+b ≤ 2^(max k l+1) := by
  have ha' := ha.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left k l))
  have hb' := hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right k l))
  rw [pow_succ]
  omega

-- Sketch: Any rational of the stated field width lies on its
-- canonical denominator, with magnitude at most the same power.
theorem width_grid {a : ℚ} {k : ℕ} (h : RatWidth k a) :
    GridBound a.den (2^k) a :=
  ⟨dvd_rfl,h.abs_le⟩

end BlockFlow.Spec
