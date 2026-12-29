import Engine.RationalArithmetic
import Engine.Library.DivisionLoop

/-!
# Stable nonnegative keys for bounded signed rational values

Shift by the common magnitude cap, then scale by its square.
The squared cap dominates every product of denominators, so distinct
fractions remain distinct under integer division. No common multiple
of the denominators is needed.
-/

namespace Engine.RationalWords.Rank

open Engine.Library

-- Sketch: Multiply both sides by the denominators, using the
-- positive gap between two different natural cross products.
theorem quot_lt {a b d e S : Nat} (hd : 0 < d) (he : 0 < e)
    (hs : d * e ≤ S) (h : a * e < b * d) :
    a * S / d < b * S / e := by
  apply (Nat.le_div_iff_mul_le he).mpr
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = (a * S / d * d) * e + d * e := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ (a * S) * e + S := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) hs
    _ = (a * e + 1) * S := by ring
    _ ≤ b * d * S := Nat.mul_le_mul_right _ h
    _ = b * S * d := by ring

theorem quot_le {a b d e S : Nat} (hd : 0 < d) (he : 0 < e)
    (hs : d * e ≤ S) :
    a * S / d ≤ b * S / e ↔ a * e ≤ b * d := by
  constructor
  · exact fun h => le_of_not_gt fun he' => h.not_gt
      (quot_lt he hd (by rwa [Nat.mul_comm]) he')
  · intro h
    apply (Nat.le_div_iff_mul_le he).mpr
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = (a * S / d * d) * e := by ring
      _ ≤ (a * S) * e := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = a * e * S := by ring
      _ ≤ b * d * S := Nat.mul_le_mul_right _ h
      _ = b * S * d := by ring

def shifted (B : Nat) (x : Words) : Nat :=
  min B x.1.1 + B * x.2 - min B x.1.2

def key (B : Nat) (x : Words) : Nat :=
  shifted B x * (B * B) / x.2

def ceiling (B : Nat) := (B + B) * (B * B)

-- Sketch: A zero denominator returns zero. Otherwise each of
-- the two positive summands is at most B times the denominator.
theorem key_le (B : Nat) (x : Words) : key B x ≤ ceiling B := by
  by_cases h : x.2 = 0
  · simp [key,h]
  have ht := Nat.le_mul_of_pos_right B (Nat.pos_of_ne_zero h)
  have ht' : shifted B x ≤ (B+B) * x.2 := by
    unfold shifted
    rw [Nat.add_mul]
    have := min_le_left B x.1.1
    omega
  apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right (B*B) ht'))
  rw [Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h)]
  exact le_rfl

variable {w : Nat} {x y : Words}

-- Sketch: The additive shift cancels in the cross product.
theorem shift_exact (h : SignedRatio.Fits x w) (hd : 0 < x.2) :
    shifted (2 ^ w) x + x.1.2 = x.1.1 + 2 ^ w * x.2 := by
  obtain ⟨ha,hb⟩ := FixedGrid.part_le_magnitude x.1
  have hp := ha.trans h.num
  have hn := hb.trans h.num
  have := Nat.le_mul_of_pos_right (2 ^ w) hd
  unfold shifted
  rw [min_eq_right hp,min_eq_right hn]
  omega

theorem key_order (hx : SignedRatio.Fits x w) (hy : SignedRatio.Fits y w)
    (hd : 0 < x.2) (he : 0 < y.2) :
    key (2 ^ w) x ≤ key (2 ^ w) y ↔ le (x,y) = true := by
  rw [key,key,quot_le hd he (Nat.mul_le_mul hx.den hy.den)]
  simp only [le, FixedGrid.le, FixedGrid.scale, decide_eq_true_eq]
  have ha := congrArg (· * y.2) (shift_exact hx hd)
  have hb := congrArg (· * x.2) (shift_exact hy he)
  constructor <;> intro h <;> nlinarith only [ha,hb,h]

end Engine.RationalWords.Rank
