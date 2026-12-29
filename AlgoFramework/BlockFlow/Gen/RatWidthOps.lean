import BlockFlow.Gen.RationalWidth

/-! Bit bounds for a fixed number of rational operations. Long sums
use a common denominator instead, so these conservative local
bounds are never iterated once per sparse entry. -/

namespace BlockFlow.Gen
namespace RatWidth

theorem mono {a : ℚ} {w v : Nat} (h : RatWidth w a) (hw : w ≤ v) : RatWidth v a :=
  ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) hw),
    h.2.trans_le (Nat.pow_le_pow_right (by decide) hw)⟩

theorem abs_le {a : ℚ} {w : Nat} (h : RatWidth w a) : |a| ≤ (2 ^ w : Nat) := by
  have hd : (1 : ℚ) ≤ a.den := by exact_mod_cast a.den_pos
  have hn : |(a.num : ℚ)| ≤ (2 ^ w : Nat) := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |a.num| ≤ ((2 ^ w : Nat) : ℤ) from by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h.1.le)
  rw [← a.num_div_den, abs_div, abs_of_nonneg (show (0 : ℚ) ≤ a.den by positivity)]
  exact (div_le_self (abs_nonneg _) hd).trans hn

theorem neg {a : ℚ} {w : Nat} (h : RatWidth w a) : RatWidth w (-a) := by
  simpa [RatWidth] using h

theorem inv {a : ℚ} {w : Nat} (h : RatWidth w a) : RatWidth w a⁻¹ := by
  have h1 : 1 < 2 ^ w := (show 1 ≤ a.den from a.den_pos).trans_lt h.2
  unfold RatWidth
  rw [Rat.num_inv, Rat.den_inv]
  have hs : a.num.sign.natAbs ≤ 1 := by
    rcases Int.lt_trichotomy a.num 0 with hneg | hz | hpos
    · simp [Int.sign_eq_neg_one_of_neg hneg]
    · simp [hz]
    · simp [Int.sign_eq_one_of_pos hpos]
  constructor
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right _ hs).trans_lt (by simpa using h.2)
  · split
    · exact h1
    · exact h.1

theorem ofNat {n w : Nat} (h : n ≤ 2 ^ w) : RatWidth (w + 1) (n : ℚ) := by
  have hp : 0 < 2 ^ w := Nat.pow_pos (by decide)
  unfold RatWidth
  simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.pow_succ]
  omega

theorem one : RatWidth 1 1 := by unfold RatWidth; decide

theorem add {a b : ℚ} {w v : Nat} (ha : RatWidth w a) (hb : RatWidth v b) :
    RatWidth (2 * (w + v) + 2) (a + b) := by
  have hmag : |a+b| ≤ (2 ^ (w + v + 1) : Nat) := by
    apply (abs_add_le _ _).trans
    have h₁ : |a| ≤ (2 ^ (w+v) : Nat) := ha.abs_le.trans (by exact_mod_cast
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ w+v by omega)))
    have h₂ : |b| ≤ (2 ^ (w+v) : Nat) := hb.abs_le.trans (by exact_mod_cast
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ w+v by omega)))
    rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hden : Denom (a.den * b.den) (a+b) :=
    ((show Denom a.den a from dvd_rfl).mono (Nat.dvd_mul_right _ _)).add
      ((show Denom b.den b from dvd_rfl).mono (Nat.dvd_mul_left _ _))
  have hp : a.den * b.den ≤ 2 ^ (w+v) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ha.2.le hb.2.le
  have h := hden.width (Nat.mul_pos a.den_pos b.den_pos) hmag hp le_rfl
  exact h.mono (by omega)

theorem sub {a b : ℚ} {w v : Nat} (ha : RatWidth w a) (hb : RatWidth v b) :
    RatWidth (2 * (w + v) + 2) (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem mul {a b : ℚ} {w v : Nat} (ha : RatWidth w a) (hb : RatWidth v b) :
    RatWidth (2 * (w + v) + 1) (a * b) := by
  have hmag : |a*b| ≤ (2 ^ (w+v) : Nat) := by
    rw [abs_mul, Nat.pow_add, Nat.cast_mul]
    exact mul_le_mul ha.abs_le hb.abs_le (abs_nonneg _) (Nat.cast_nonneg _)
  have hden := (show Denom a.den a from dvd_rfl).mul (show Denom b.den b from dvd_rfl)
  have hp : a.den * b.den ≤ 2 ^ (w+v) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ha.2.le hb.2.le
  exact (hden.width (Nat.mul_pos a.den_pos b.den_pos) hmag hp le_rfl).mono (by omega)

theorem div {a b : ℚ} {w v : Nat} (ha : RatWidth w a) (hb : RatWidth v b) :
    RatWidth (2 * (w + v) + 1) (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

end RatWidth
end BlockFlow.Gen
