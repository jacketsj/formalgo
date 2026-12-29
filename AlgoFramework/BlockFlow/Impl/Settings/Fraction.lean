import Mathlib
import Engine.Charged
import Engine.Library.CeilLogPlan

/-!
# Unreduced nonnegative integer fractions

Public settings arithmetic uses pairs of natural numbers, with
positive denominator. Each arithmetic operation takes a fixed
number of integer operations; no rational normalization or
real-number operation is required. The interpretation is exact,
including the totalized division-by-zero convention.
-/

namespace BlockFlow.Impl.Settings

open Engine Engine.Library

/-- A nonnegative rational represented without a normalization scan. -/
structure Fraction where
  num : ℕ
  den : ℕ
  den_pos : 0 < den

namespace Fraction

/-- Embed an integer. -/
def ofNat (n : ℕ) : Fraction := ⟨n, 1, by decide⟩

instance : NatCast Fraction := ⟨ofNat⟩
instance (n : ℕ) : OfNat Fraction n := ⟨ofNat n⟩

/-- Real interpretation used solely by the mathematical proofs. -/
noncomputable def model (a : Fraction) : ℝ := (a.num : ℝ) / a.den

@[simp] theorem model_nat (n : ℕ) : (ofNat n).model = n := by simp [model, ofNat]
@[simp] theorem model_natCast (n : ℕ) : ((n : Fraction)).model = n := model_nat n
@[simp] theorem model_ofNat (n : ℕ) : (OfNat.ofNat n : Fraction).model = (n : ℝ) :=
  model_nat n

/-- Positive denominator implies a nonnegative interpretation. -/
theorem model_nonneg (a : Fraction) : 0 ≤ a.model := by unfold model; positivity

/-- Add by the common product denominator. -/
def add (a b : Fraction) : Fraction :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Multiply the two components. -/
def mul (a b : Fraction) : Fraction :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Divide by a nonzero numerator, with the usual totalized zero case. -/
def div (a b : Fraction) : Fraction :=
  if h : b.num = 0 then ofNat 0
  else ⟨a.num * b.den, a.den * b.num, Nat.mul_pos a.den_pos (Nat.pos_of_ne_zero h)⟩

instance : Add Fraction := ⟨add⟩
instance : Mul Fraction := ⟨mul⟩
instance : Div Fraction := ⟨div⟩

/-- Two multiplications and one addition implement fraction addition. -/
-- Sketch: Clear the positive denominators.
@[simp] theorem model_add (a b : Fraction) : (a + b).model = a.model + b.model := by
  change (add a b).model = _
  unfold add model
  push_cast
  have ha : (a.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt a.den_pos)
  have hb : (b.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b.den_pos)
  field_simp

/-- Component products implement exact fraction multiplication. -/
-- Sketch: Distribute the two products across the ratio.
@[simp] theorem model_mul (a b : Fraction) : (a * b).model = a.model * b.model := by
  change (mul a b).model = _
  simp [mul, model, mul_div_mul_comm]

/-- The fraction division implements totalized real division. -/
-- Sketch: Split the zero numerator and clear the remaining denominators.
@[simp] theorem model_div (a b : Fraction) : (a / b).model = a.model / b.model := by
  change (div a b).model = _
  unfold div
  split
  · rename_i h
    simp [model, ofNat, h]
  · rename_i h
    unfold model
    push_cast
    have ha : (a.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt a.den_pos)
    have hb : (b.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b.den_pos)
    have hn : (b.num : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

/-- Fixed-size square operation. -/
def sq (a : Fraction) : Fraction := a * a
/-- Fixed-size cube operation. -/
def cube (a : Fraction) : Fraction := a * a * a

@[simp] theorem model_sq (a : Fraction) : a.sq.model = a.model ^ 2 := by simp [sq, pow_two]
@[simp] theorem model_cube (a : Fraction) : a.cube.model = a.model ^ 3 := by
  simp [cube, pow_succ]

/-- Compare fractions by cross-products. -/
def le (a b : Fraction) : Bool := decide (a.num * b.den ≤ b.num * a.den)

/-- The cross-product comparison is exact. -/
-- Sketch: Both denominators are positive.
theorem le_eq_true (a b : Fraction) : le a b = true ↔ a.model ≤ b.model := by
  simp only [le, decide_eq_true_eq, model]
  rw [div_le_div_iff₀ (by exact_mod_cast a.den_pos) (by exact_mod_cast b.den_pos)]
  exact_mod_cast (show a.num * b.den ≤ b.num * a.den ↔
    a.num * b.den ≤ b.num * a.den from Iff.rfl)

/-- Keep the smaller input pair, without modifying its components. -/
def min (a b : Fraction) : Fraction := if le a b then a else b
/-- Keep the larger input pair, without modifying its components. -/
def max (a b : Fraction) : Fraction := if le a b then b else a

@[simp] theorem model_min (a b : Fraction) : (min a b).model = Min.min a.model b.model := by
  unfold min
  split
  · rw [min_eq_left ((le_eq_true a b).mp ‹_›)]
  · rw [min_eq_right (le_of_not_ge (fun h => ‹¬le a b = true› ((le_eq_true a b).mpr h)))]

@[simp] theorem model_max (a b : Fraction) : (max a b).model = Max.max a.model b.model := by
  unfold max
  split
  · rw [max_eq_right ((le_eq_true a b).mp ‹_›)]
  · rw [max_eq_left (le_of_not_ge (fun h => ‹¬le a b = true› ((le_eq_true a b).mpr h)))]

/-- Natural ceiling of an unreduced fraction. -/
def ceil (a : Fraction) : ℕ := (a.num + a.den - 1) / a.den

/-- The integer formula computes the natural ceiling exactly. -/
-- Sketch: Apply the integer division upper-bound equivalence in
-- both directions and transport the real ceiling inequality.
@[simp] theorem ceil_model (a : Fraction) : a.ceil = ⌈a.model⌉₊ := by
  have hd := a.den_pos
  have ha : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have h₁ : a.num ≤ a.den * ⌈a.model⌉₊ := by
    have h := Nat.le_ceil a.model
    rw [model, div_le_iff₀ ha, mul_comm] at h
    exact_mod_cast h
  apply Nat.le_antisymm
  · unfold ceil
    apply (Nat.div_le_iff_le_mul_add_pred a.den_pos).mpr
    omega
  · apply Nat.ceil_le.mpr
    rw [model, div_le_iff₀ ha, mul_comm]
    have h := (Nat.div_le_iff_le_mul_add_pred (a := a.num + a.den - 1)
      (b := a.den) (c := a.ceil) a.den_pos).mp le_rfl
    exact_mod_cast (show a.num ≤ a.den * a.ceil by omega)

/-- Charged ceiling-logarithm of an integer ratio. -/
def logPlan (a : Fraction) : Charged ℕ :=
  (Charged.pay 3 a.ceil).thenDo ceilLogPlan

/-- The charged logarithm matches the real ceiling-logarithm formula. -/
-- Sketch: Substitute the integer ceiling and binary log values.
theorem logPlan_value (a : Fraction) :
    (logPlan a).value = Nat.clog 2 ⌈a.model⌉₊ := by
  simp [logPlan]

/-- Logarithm work includes the ceiling arithmetic. -/
-- Sketch: The verified binary logarithm traverses at most its output bits.
theorem logPlan_cost (a : Fraction) : (logPlan a).cost ≤ 8 + 2 * (logPlan a).value := by
  have h := ceilLogPlan_cost a.ceil
  simp only [logPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value, Charged.thenDo_value,
    ceilLogPlan_value]
  omega

end Fraction
end BlockFlow.Impl.Settings
