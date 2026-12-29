import Mathlib

/-! Nonnegative unreduced rational words. Inputs need no normalization.
An ordinary pair stores a numerator and denominator. Positive denominators
are the interface validity condition; the raw natural operations are total.
The real interpretation and rounding theorems are independent of the
execution plans and the physical word bounds. -/

namespace Engine.NatFraction

abbrev Parts := Nat × Nat

def valid (p : Parts) : Prop := 0 < p.2

noncomputable def model (p : Parts) : ℝ := (p.1 : ℝ) / p.2

def ofNat (n : Nat) : Parts := (n, 1)
def add (a b : Parts) : Parts := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def mul (a b : Parts) : Parts := (a.1 * b.1, a.2 * b.2)
def div (a b : Parts) : Parts :=
  if b.1 = 0 then ofNat 0 else (a.1 * b.2, a.2 * b.1)

def le (a b : Parts) : Prop := a.1 * b.2 ≤ b.1 * a.2
instance (a b : Parts) : Decidable (le a b) := inferInstanceAs (Decidable (_ ≤ _))

def min (a b : Parts) : Parts := if le a b then a else b
def max (a b : Parts) : Parts := if le a b then b else a

theorem valid_ofNat (n : Nat) : valid (ofNat n) := by simp [valid, ofNat]

theorem valid_add {a b : Parts} (ha : valid a) (hb : valid b) : valid (add a b) :=
  Nat.mul_pos ha hb

theorem valid_mul {a b : Parts} (ha : valid a) (hb : valid b) : valid (mul a b) :=
  Nat.mul_pos ha hb

theorem valid_div {a b : Parts} (ha : valid a) : valid (div a b) := by
  unfold div
  split
  · exact valid_ofNat _
  · exact Nat.mul_pos ha (Nat.pos_of_ne_zero ‹b.1 ≠ 0›)

theorem valid_min {a b : Parts} (ha : valid a) (hb : valid b) : valid (min a b) := by
  unfold min
  split <;> assumption

theorem valid_max {a b : Parts} (ha : valid a) (hb : valid b) : valid (max a b) := by
  unfold max
  split <;> assumption

theorem model_nonneg (p : Parts) : 0 ≤ model p := by unfold model; positivity

@[simp] theorem model_ofNat (n : Nat) : model (ofNat n) = n := by simp [model, ofNat]

@[simp] theorem model_add {a b : Parts} (ha : valid a) (hb : valid b) :
    model (add a b) = model a + model b := by
  unfold valid at ha hb
  unfold add model
  push_cast
  have h'a : (a.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have h'b : (b.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  field_simp

@[simp] theorem model_mul (a b : Parts) : model (mul a b) = model a * model b := by
  simp [mul, model, mul_div_mul_comm]

@[simp] theorem model_div {a b : Parts} (ha : valid a) (hb : valid b) :
    model (div a b) = model a / model b := by
  unfold valid at ha hb
  unfold div
  split
  · simp [model, ofNat, ‹b.1 = 0›]
  · unfold model
    push_cast
    have h'a : (a.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
    have h'b : (b.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
    have hn : (b.1 : ℝ) ≠ 0 := by exact_mod_cast ‹b.1 ≠ 0›
    field_simp

theorem le_iff {a b : Parts} (ha : valid a) (hb : valid b) :
    le a b ↔ model a ≤ model b := by
  unfold valid at ha hb
  unfold le model
  rw [div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

@[simp] theorem model_min {a b : Parts} (ha : valid a) (hb : valid b) :
    model (min a b) = Min.min (model a) (model b) := by
  unfold min
  split
  · rw [min_eq_left ((le_iff ha hb).mp ‹_›)]
  · rw [min_eq_right (le_of_not_ge fun h => ‹¬le a b› ((le_iff ha hb).mpr h))]

@[simp] theorem model_max {a b : Parts} (ha : valid a) (hb : valid b) :
    model (max a b) = Max.max (model a) (model b) := by
  unfold max
  split
  · rw [max_eq_right ((le_iff ha hb).mp ‹_›)]
  · rw [max_eq_left (le_of_not_ge fun h => ‹¬le a b› ((le_iff ha hb).mpr h))]

/-- Scaled floor and ceiling use one natural quotient each. -/
def scaleFloor (S : Nat) (p : Parts) : Nat := (S * p.1) / p.2
def scaleCeil (S : Nat) (p : Parts) : Nat := (S * p.1 + p.2 - 1) / p.2

theorem scaleFloor_model (S : Nat) (p : Parts) :
    scaleFloor S p = ⌊(S : ℝ) * model p⌋₊ := by
  simp [scaleFloor, model, ← Nat.floor_div_eq_div (K := ℝ), Nat.cast_mul, mul_div_assoc]

/-- Clear the positive denominator in each direction of the ceiling
inequality. Divisor zero has the same total result in both models. -/
theorem ceil_div_eq (n d : Nat) :
    (n + d - 1) / d = ⌈(n : ℝ) / d⌉₊ := by
  by_cases hd : d = 0
  · simp [hd]
  have hp : 0 < d := Nat.pos_of_ne_zero hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hp
  have h₁ : n ≤ d * ⌈(n : ℝ) / d⌉₊ := by
    have h := Nat.le_ceil ((n : ℝ) / d)
    rw [div_le_iff₀ hdR, mul_comm] at h
    exact_mod_cast h
  apply Nat.le_antisymm
  · apply (Nat.div_le_iff_le_mul_add_pred hp).mpr
    omega
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hdR, mul_comm]
    have h := (Nat.div_le_iff_le_mul_add_pred (a := n + d - 1)
      (b := d) (c := (n + d - 1) / d) hp).mp le_rfl
    exact_mod_cast (show n ≤ d * ((n + d - 1) / d) by omega)

theorem scaleCeil_model (S : Nat) (p : Parts) :
    scaleCeil S p = ⌈(S : ℝ) * model p⌉₊ := by
  rw [scaleCeil, ceil_div_eq, model, Nat.cast_mul, mul_div_assoc]

end Engine.NatFraction
