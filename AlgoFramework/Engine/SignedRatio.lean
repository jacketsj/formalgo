import Engine.FixedGridBounds
import Engine.FixedGridRatioLoopPlan

/-! Unreduced signed numerator and positive natural denominator.
Exact fraction products and differences use the existing signed
parts arithmetic. Rounding occurs only at the final fixed-grid
conversion; there is no intermediate truncation or gcd scan. -/

namespace Engine.SignedRatio
open Engine.FixedGrid

abbrev Ratio := Parts × Nat

def valid (a : Ratio) : Prop := 0 < a.2

noncomputable def model (a : Ratio) : ℝ := raw a.1 / (a.2 : ℝ)

def sub (a b : Ratio) : Ratio :=
  (FixedGrid.sub (scale b.2 a.1) (scale a.2 b.1), a.2 * b.2)

def mul (a b : Ratio) : Ratio := (rawMul a.1 b.1, a.2 * b.2)

theorem valid_sub {a b : Ratio} (ha : valid a) (hb : valid b) : valid (sub a b) :=
  Nat.mul_pos ha hb

theorem valid_mul {a b : Ratio} (ha : valid a) (hb : valid b) : valid (mul a b) :=
  Nat.mul_pos ha hb

theorem model_sub {a b : Ratio} (ha : valid a) (hb : valid b) :
    model (sub a b) = model a - model b := by
  unfold sub model
  rw [raw_sub, raw_scale, raw_scale, Nat.cast_mul]
  have hd₁ : (a.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hd₂ : (b.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  field_simp

theorem model_mul (a b : Ratio) :
    model (mul a b) = model a * model b := by
  unfold mul model
  rw [raw_rawMul, Nat.cast_mul, mul_div_mul_comm]

/-- Both represented components have separate explicit magnitude caps.
The total signed magnitude bounds each of the two natural halves. -/
structure Fits (a : Ratio) (w : Nat) : Prop where
  num : magnitude a.1 ≤ 2 ^ w
  den : a.2 ≤ 2 ^ w

theorem Fits.mono {a : Ratio} {w v : Nat} (h : Fits a w) (hw : w ≤ v) : Fits a v :=
  ⟨h.num.trans (Nat.pow_le_pow_right (by decide) hw),
    h.den.trans (Nat.pow_le_pow_right (by decide) hw)⟩

theorem Fits.sub {a b : Ratio} {w v : Nat} (ha : Fits a w) (hb : Fits b v) :
    Fits (sub a b) (w + v + 1) := by
  have h₁ : b.2 * magnitude a.1 ≤ 2 ^ (w + v) := by
    rw [Nat.add_comm w v, Nat.pow_add]
    exact Nat.mul_le_mul hb.den ha.num
  have h₂ : a.2 * magnitude b.1 ≤ 2 ^ (w + v) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ha.den hb.num
  refine ⟨?_, ?_⟩
  · apply (sub_magnitude _ _).trans
    rw [scale_magnitude, scale_magnitude, Nat.pow_succ]
    omega
  · change a.2 * b.2 ≤ _
    have h : a.2 * b.2 ≤ 2 ^ (w + v) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul ha.den hb.den
    exact h.trans (Nat.pow_le_pow_right (by decide) (show w + v ≤ w + v + 1 by omega))

theorem Fits.mul {a b : Ratio} {w v : Nat} (ha : Fits a w) (hb : Fits b v) :
    Fits (mul a b) (w + v) := by
  refine ⟨?_, ?_⟩
  · apply (rawMul_magnitude _ _).trans
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ha.num hb.num
  · change a.2 * b.2 ≤ _
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ha.den hb.den

def convert (S : Nat) (a : Ratio) : Parts := ofRatio S a.1 a.2

theorem convert_eq (S : Nat) (a : Ratio) :
    convert S a = truncateReal S (model a) := ofRatio_eq_truncateReal S a.1 a.2

end Engine.SignedRatio
