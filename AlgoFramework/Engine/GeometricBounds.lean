import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! Elementary geometric decay and growth bounds in a linear ordered
field, proved using Bernoulli's inequality. -/

namespace Engine.GeometricBounds

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

private theorem product_le_one {p : α} (hp : 0 ≤ p) (hu : p ≤ 1) (n : Nat) :
    (1 - p) ^ n * (1 + p) ^ n ≤ 1 := by
  rw [← mul_pow]
  calc
    ((1 - p) * (1 + p)) ^ n ≤ (1 : α) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hu) (add_nonneg zero_le_one hp))
        (by nlinarith [sq_nonneg p]) n
    _ = 1 := one_pow n

/-- A geometric power is at most one half once its total decrement
is at least one. -/
theorem decay {p : α} {n : Nat} (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : 1 ≤ (n : α) * p) : (1 - p) ^ n ≤ 1 / 2 := by
  have ha : 0 ≤ (1 - p) ^ n := pow_nonneg (sub_nonneg.mpr hu) _
  have hb := one_add_mul_le_pow (a := p) (by linarith) n
  apply (le_div_iff₀ (by norm_num : (0 : α) < 2)).mpr
  calc
    (1 - p) ^ n * 2 ≤ (1 - p) ^ n * (1 + (n : α) * p) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    _ ≤ (1 - p) ^ n * (1 + p) ^ n := mul_le_mul_of_nonneg_left hb ha
    _ ≤ 1 := product_le_one hp hu n

private theorem growth_half {p : α} {n : Nat} (hp : 0 ≤ p)
    (h : (n : α) * p ≤ 1 / 2) : (1 + p) ^ n ≤ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  have hc : (1 : α) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  have hp' := mul_le_mul_of_nonneg_right hc hp
  rw [one_mul] at hp'
  have hu : p ≤ 1 := by linarith
  have hb := one_add_mul_le_pow (a := -p) (by linarith) n
  have hl : (1 : α) / 2 ≤ (1 - p) ^ n := by
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
    linarith
  have hm := mul_le_mul_of_nonneg_right hl (pow_nonneg (add_nonneg zero_le_one hp) n)
  have ht := hm.trans (product_le_one hp hu n)
  linarith

/-- Bound a geometric power by an integer power of two using a bound
on its total increment. -/
theorem growth {p : α} {n k : Nat} (hp : 0 ≤ p) (h : (n : α) * p ≤ k) :
    (1 + p) ^ n ≤ 2 ^ (2 * k) := by
  by_cases hk : k = 0
  · subst k
    have hz : (n : α) * p = 0 :=
      le_antisymm (by simpa using h) (mul_nonneg (Nat.cast_nonneg _) hp)
    rcases mul_eq_zero.mp hz with hn | hp'
    · simp [Nat.cast_eq_zero.mp hn]
    · simp [hp']
  let a := p / (2 * (k : α))
  have hr : 0 < 2 * (k : α) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  have ha : 0 ≤ a := div_nonneg hp hr.le
  have hs : (n : α) * a ≤ 1 / 2 := by
    dsimp [a]
    rw [← mul_div_assoc, div_le_iff₀ hr]
    linarith
  have hc : ((2 * k : Nat) : α) * a = p := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, a]
    exact mul_div_cancel₀ p hr.ne'
  have hb : 1 + p ≤ (1 + a) ^ (2 * k) := by
    rw [← hc]
    exact one_add_mul_le_pow (by linarith) _
  calc
    (1 + p) ^ n ≤ ((1 + a) ^ (2 * k)) ^ n :=
      pow_le_pow_left₀ (add_nonneg zero_le_one hp) hb n
    _ = ((1 + a) ^ n) ^ (2 * k) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (2 * k) := pow_le_pow_left₀
      (pow_nonneg (add_nonneg zero_le_one ha) n) (growth_half ha hs) _

end Engine.GeometricBounds

