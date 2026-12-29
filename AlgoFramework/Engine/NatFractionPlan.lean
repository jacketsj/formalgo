import Engine.NatFraction
import Engine.Library.Division

/-! Natural quotient plans for rational serialization. The two rounding
operations use the checked binary long division implementation. Their
local work is linear in the bit bound of the prepared dividend, without
assigning division unit cost. -/

namespace Engine.NatFraction
open Engine.Library

abbrev ScaleInput := Nat × Parts

def floorDividend (x : ScaleInput) : Nat := x.1 * x.2.1
def ceilDividend (x : ScaleInput) : Nat := x.1 * x.2.1 + x.2.2 - 1

def scaleFloorPlan : Algorithm (fun x : ScaleInput => scaleFloor x.1 x.2) :=
  quotient.prepare (fun x => (floorDividend x, x.2.2))

def scaleCeilPlan : Algorithm (fun x : ScaleInput => scaleCeil x.1 x.2) :=
  quotient.prepare (fun x => (ceilDividend x, x.2.2))

def floorWork (x : ScaleInput) : Nat := 4 * (floorDividend x).log2 + 7
def ceilWork (x : ScaleInput) : Nat := 4 * (ceilDividend x).log2 + 7

theorem scaleFloorPlan_cost (x : ScaleInput) : scaleFloorPlan.cost x ≤ floorWork x := by
  have h := quotient_cost_le (floorDividend x) x.2.2
  change 1 + quotient.cost (floorDividend x, x.2.2) ≤ _
  unfold floorWork
  omega

theorem scaleCeilPlan_cost (x : ScaleInput) : scaleCeilPlan.cost x ≤ ceilWork x := by
  have h := quotient_cost_le (ceilDividend x) x.2.2
  change 1 + quotient.cost (ceilDividend x, x.2.2) ≤ _
  unfold ceilWork
  omega

theorem floorDividend_le_bits {x : ScaleInput} {s n : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : x.2.1 ≤ 2 ^ n) : floorDividend x ≤ 2 ^ (s + n) := by
  rw [floorDividend, Nat.pow_add]
  exact Nat.mul_le_mul hs hn

theorem ceilDividend_le_bits {x : ScaleInput} {s n d : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : x.2.1 ≤ 2 ^ n) (hd : x.2.2 ≤ 2 ^ d) :
    ceilDividend x ≤ 2 ^ (Max.max (s + n) d + 1) := by
  have h₁ := floorDividend_le_bits hs hn
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (s + n) d)
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (s + n) d)
  rw [Nat.pow_succ]
  unfold ceilDividend
  unfold floorDividend at h₁
  omega

/-- The intermediate dividend, including the outward rounding offset,
and the divisor may use different width caps. -/
theorem scaleFloor_work_le_bits {x : ScaleInput} {s n : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : x.2.1 ≤ 2 ^ n) :
    floorWork x ≤ 4 * (s + n) + 7 := by
  have h := Nat.log_mono_right (b := 2) (floorDividend_le_bits hs hn)
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at h
  unfold floorWork
  omega

theorem scaleCeil_work_le_bits {x : ScaleInput} {s n d : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : x.2.1 ≤ 2 ^ n) (hd : x.2.2 ≤ 2 ^ d) :
    ceilWork x ≤ 4 * (Max.max (s + n) d + 1) + 7 := by
  have h := Nat.log_mono_right (b := 2) (ceilDividend_le_bits hs hn hd)
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at h
  unfold ceilWork
  omega

theorem scaleFloor_le_bits {x : ScaleInput} {s n : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : x.2.1 ≤ 2 ^ n) :
    scaleFloor x.1 x.2 ≤ 2 ^ (s + n) :=
  (Nat.div_le_self _ _).trans (floorDividend_le_bits hs hn)

theorem scaleCeil_le_bits {x : ScaleInput} {s n d : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : x.2.1 ≤ 2 ^ n) (hd : x.2.2 ≤ 2 ^ d) :
    scaleCeil x.1 x.2 ≤ 2 ^ (Max.max (s + n) d + 1) :=
  (Nat.div_le_self _ _).trans (ceilDividend_le_bits hs hn hd)

end Engine.NatFraction
