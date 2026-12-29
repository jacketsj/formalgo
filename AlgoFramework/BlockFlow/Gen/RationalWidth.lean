import BlockFlow.Gen.CommonDenominator

/-!
# Bit width from rational magnitude and common denominator

Canonical reduced fractions need at most the magnitude bits plus
the shared denominator's bits. A multiword representation with
w-bit limbs covers both integers using a ceiling quotient of this
bit bound; the extra sign needs one bit.
-/

namespace BlockFlow.Gen

/-- A rational's two integer fields fit the given bit envelope. -/
def RatWidth (bits : ℕ) (q : ℚ) : Prop :=
  q.num.natAbs < 2 ^ bits ∧ q.den < 2 ^ bits

-- Sketch: The canonical numerator is q times its denominator.
-- Taking absolute value and using a positive denominator gives
-- the magnitude bound on the numerator.
theorem rat_num_le (q : ℚ) (M : ℕ) (h : |q| ≤ M) : q.num.natAbs ≤ M * q.den := by
  have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hh : |(q.num : ℚ)| = |q| * q.den := by
    have hh := congrArg abs q.num_div_den
    rw [abs_div, abs_of_pos hd] at hh
    exact (div_eq_iff hd.ne').mp hh
  have hle := mul_le_mul_of_nonneg_right h hd.le
  rw [← hh] at hle
  have hle' : |q.num| ≤ ((M * q.den : ℕ) : ℤ) := by exact_mod_cast hle
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact hle'

-- Sketch: A denominator dividing D is at most D, and its canonical
-- numerator is bounded by M·D. No common-denominator numerator is
-- stored in the canonical representation.
theorem Denom.num_le {q : ℚ} {D M : ℕ} (h : Denom D q) (hD : 0 < D) (hm : |q| ≤ M) :
    q.num.natAbs ≤ M * D := (rat_num_le q M hm).trans (Nat.mul_le_mul_left _ (h.den_le hD))

-- Sketch: Multiply the magnitude and denominator powers of two,
-- leaving one additional bit for the strict inequalities.
theorem Denom.width {q : ℚ} {D M k l : ℕ} (h : Denom D q) (hD : 0 < D) (hm : |q| ≤ M)
    (hDb : D ≤ 2 ^ k) (hMb : M ≤ 2 ^ l) : RatWidth (k + l + 1) q := by
  have hnum := (h.num_le hD hm).trans (Nat.mul_le_mul hMb hDb)
  have hden := (h.den_le hD).trans hDb
  constructor
  · rw [pow_add, pow_one, pow_add]
    rw [Nat.mul_comm (2 ^ k) (2 ^ l)]
    have hp : 0 < (2 : ℕ) ^ l * 2 ^ k := by positivity
    omega
  · exact hden.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

/-- Number of w-bit machine words sufficient for one unsigned
integer with the stated bit envelope, using one more word for sign. -/
def rationalLimbs (bits w : ℕ) : ℕ := (bits + w - 1) / w + 1

-- Sketch: The Euclidean quotient with the upward adjustment
-- covers all bits whenever the word width is positive.
theorem rationalLimbs_covers (bits w : ℕ) (hw : 0 < w) : bits ≤ rationalLimbs bits w * w := by
  unfold rationalLimbs
  have h := Nat.mod_add_div (bits + w - 1) w
  have hmod := Nat.mod_lt (bits + w - 1) hw
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((bits + w - 1) / w) w]
  omega

end BlockFlow.Gen
