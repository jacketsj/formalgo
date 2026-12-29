import BlockFlow.Gen.RatWidthOps

/-!
# Additive widths for repeated rational operations

The reduced numerator is at most the unreduced numerator in
absolute value. This gives a linear bound over a sequence of
bounded factors, and over sums with a bounded number of terms
whose denominators may differ.
-/

namespace BlockFlow.Gen.RatWidth

variable {w v : ℕ} {a b : ℚ}

-- Sketch: Cancel the positive canonical denominator after
-- comparing the two cross products in absolute value.
private theorem reduced_le (x : ℚ) (n : ℤ) (D E : ℕ)
    (hd : x.den ≤ D * E) (h : x.num * D * E = n * x.den) :
    x.num.natAbs ≤ n.natAbs := by
  have he := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc] at he
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hd).trans_eq he) x.den_pos

private theorem pair_lt {s t : ℕ} (hs : s < 2 ^ w) (ht : t < 2 ^ v) :
    s * t < 2 ^ (w + v) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hs ht

-- Sketch: Neither reduced field exceeds the corresponding product.
theorem mul_tight (ha : RatWidth w a) (hb : RatWidth v b) :
    RatWidth (w + v) (a*b) := by
  have hd := Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)
  refine ⟨(reduced_le _ _ _ _ hd (Rat.mul_num_den' a b)).trans_lt ?_,
    hd.trans_lt (pair_lt ha.2 hb.2)⟩
  rw [Int.natAbs_mul]
  exact pair_lt ha.1 hb.1

-- Sketch: The two cross products each fit the combined width.
-- One extra bit covers their sum regardless of signs.
theorem add_tight (ha : RatWidth w a) (hb : RatWidth v b) :
    RatWidth (w + v + 1) (a+b) := by
  have hd := Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.add_den_dvd a b)
  have he := reduced_le _ _ _ _ hd (Rat.add_num_den' a b)
  refine ⟨he.trans_lt ((Int.natAbs_add_le _ _).trans_lt ?_),
    (hd.trans_lt (pair_lt ha.2 hb.2)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    pow_succ, Nat.mul_two, Nat.mul_comm b.num.natAbs]
  exact Nat.add_lt_add (pair_lt ha.1 hb.2) (pair_lt ha.2 hb.1)

end BlockFlow.Gen.RatWidth
