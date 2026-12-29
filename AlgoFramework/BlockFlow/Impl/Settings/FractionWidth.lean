import BlockFlow.Impl.Settings.Fraction

/-!
# Explicit integer width rules for unreduced fractions

The settings formulas apply a fixed number of integer operations to
nonnegative fractions. Bounds on numerator and denominator bit lengths
compose additively even without reduction to lowest terms.
-/

namespace BlockFlow.Impl.Settings

/-- Natural word magnitude envelope. -/
def NatFits (x w : ℕ) : Prop := x ≤ 2 ^ w

namespace NatFits

variable {x y a b : ℕ}

/-- Widen a magnitude envelope. -/
theorem mono (h : NatFits x a) (hab : a ≤ b) : NatFits x b :=
  h.trans (Nat.pow_le_pow_right (by decide) hab)

/-- Shrink a represented value while retaining its width. -/
theorem of_le (h : NatFits x a) (hxy : y ≤ x) : NatFits y a :=
  hxy.trans h

/-- Every integer fits in the word indexed by its own value. -/
theorem self (x : ℕ) : NatFits x x := Nat.lt_two_pow_self.le

/-- Constants bounded by 2^20 fit every word at least twenty bits wide. -/
theorem const (x w : ℕ) (hx : x ≤ 2 ^ 20) (hw : 20 ≤ w) : NatFits x w :=
  (show NatFits x 20 from hx).mono hw

/-- Addition uses one additional bit over the larger operand. -/
theorem add (hx : NatFits x a) (hy : NatFits y b) : NatFits (x + y) (max a b + 1) := by
  have hx' := hx.mono (le_max_left a b)
  have hy' := hy.mono (le_max_right a b)
  unfold NatFits at *
  rw [pow_succ]
  omega

/-- Multiplication adds the two operand width bounds. -/
theorem mul (hx : NatFits x a) (hy : NatFits y b) : NatFits (x * y) (a + b) := by
  unfold NatFits at *
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

/-- A fixed natural power multiplies the width by its exponent. -/
theorem pow (hx : NatFits x a) (k : ℕ) : NatFits (x ^ k) (a * k) := by
  unfold NatFits at *
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx k

/-- Selecting either operand needs only the larger width. -/
theorem max (hx : NatFits x a) (hy : NatFits y b) : NatFits (max x y) (max a b) :=
  max_le (hx.mono (le_max_left _ _)) (hy.mono (le_max_right _ _))

/-- The ceiling logarithm itself is bounded by the word width. -/
theorem clog_le (hx : NatFits x a) : Nat.clog 2 x ≤ a := Nat.clog_le_of_le_pow hx

end NatFits

namespace Fraction

/-- Every numerator and denominator fits the indicated finite word. -/
structure Fits (x : Fraction) (w : ℕ) : Prop where
  num : NatFits x.num w
  den : NatFits x.den w

variable {x y : Fraction} {a b : ℕ}

/-- Increase the shared numerator and denominator bound. -/
theorem Fits.mono (hx : x.Fits a) (hab : a ≤ b) : x.Fits b :=
  ⟨hx.num.mono hab, hx.den.mono hab⟩

/-- Embedding a natural preserves its word width. -/
theorem fits_ofNat {n w : ℕ} (hn : NatFits n w) : (ofNat n).Fits w :=
  ⟨hn, one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))⟩

/-- Natural cast has the same represented word bound. -/
theorem fits_natCast {n w : ℕ} (hn : NatFits n w) : (n : Fraction).Fits w := fits_ofNat hn

/-- Addition uses the sum of operand widths plus one. -/
-- Sketch: Its numerator adds two cross-products, and its denominator
-- is their common product.
theorem Fits.add (hx : x.Fits a) (hy : y.Fits b) : (x + y).Fits (a + b + 1) := by
  change (Fraction.add x y).Fits _
  refine ⟨?_, ?_⟩
  · change NatFits (x.num * y.den + y.num * x.den) _
    exact ((hx.num.mul hy.den).add (hy.num.mul hx.den)).mono (by omega)
  · exact (hx.den.mul hy.den).mono (by omega)

/-- Multiplication uses the sum of the operand widths. -/
-- Sketch: Both represented fields are component products.
theorem Fits.mul (hx : x.Fits a) (hy : y.Fits b) : (x * y).Fits (a + b) :=
  ⟨hx.num.mul hy.num, hx.den.mul hy.den⟩

/-- Division uses the sum of the two word widths. -/
-- Sketch: The nonzero divisor swaps its components; zero returns zero.
theorem Fits.div (hx : x.Fits a) (hy : y.Fits b) : (x / y).Fits (a + b) := by
  change (Fraction.div x y).Fits _
  unfold Fraction.div
  split
  · exact fits_ofNat (Nat.zero_le _)
  · exact ⟨hx.num.mul hy.den, hx.den.mul hy.num⟩

/-- A fixed square doubles the width. -/
theorem Fits.sq (hx : x.Fits a) : x.sq.Fits (2 * a) := by
  change (x * x).Fits _
  exact (hx.mul hx).mono (by omega)

/-- A fixed cube triples the width. -/
theorem Fits.cube (hx : x.Fits a) : x.cube.Fits (3 * a) := by
  change (x * x * x).Fits _
  exact ((hx.mul hx).mul hx).mono (by omega)

/-- Taking a minimum retains one of the operand pairs. -/
theorem Fits.min (hx : x.Fits a) (hy : y.Fits b) : (min x y).Fits (Max.max a b) := by
  unfold Fraction.min
  split
  · exact hx.mono (le_max_left _ _)
  · exact hy.mono (le_max_right _ _)

/-- Taking a maximum retains one of the operand pairs. -/
theorem Fits.max (hx : x.Fits a) (hy : y.Fits b) : (max x y).Fits (Max.max a b) := by
  unfold Fraction.max
  split
  · exact hy.mono (le_max_right _ _)
  · exact hx.mono (le_max_left _ _)

/-- The integer ceiling does not exceed the represented numerator. -/
-- Sketch: Its positive denominator is at least one.
theorem ceil_le_num (x : Fraction) : x.ceil ≤ x.num := by
  rw [ceil_model]
  apply Nat.ceil_le.mpr
  unfold model
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast x.den_pos)

/-- The exact integer ceiling fits the same bound. -/
theorem Fits.ceil (hx : x.Fits a) : NatFits x.ceil a := hx.num.of_le (ceil_le_num x)

/-- The charged ceiling logarithm is at most the common word width. -/
theorem Fits.logPlan (hx : x.Fits a) : (x.logPlan).value ≤ a := by
  rw [logPlan_value, ← ceil_model]
  exact hx.ceil.clog_le

/-- Cross-products for comparison and arithmetic fit the sum of
the operand widths. -/
theorem Fits.cross (hx : x.Fits a) (hy : y.Fits b) :
    NatFits (x.num * y.den) (a + b) ∧ NatFits (y.num * x.den) (a + b) :=
  ⟨hx.num.mul hy.den, by simpa only [Nat.add_comm a b] using hy.num.mul hx.den⟩

end Fraction
end BlockFlow.Impl.Settings
