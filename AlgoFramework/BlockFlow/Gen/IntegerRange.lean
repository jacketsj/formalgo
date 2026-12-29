import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-!
# A list-sum magnitude estimate for exact integer scans
-/

namespace BlockFlow.Gen

/-- Magnitude of a partial list sum with bounded summands. -/
-- Sketch: Repeated application of the triangle inequality.
theorem absListSum_le {A : Type} (f : A → ℤ) (C : ℤ)
    (hf : ∀ i, |f i| ≤ C) (es : List A) :
    |(es.map f).sum| ≤ (es.length : ℤ) * C := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ]
    exact (abs_add_le _ _).trans ((add_le_add (hf e) ih).trans_eq (by ring))

/-- Two quantities bounded by B^k have sum bounded by B^(k+1) for B≥2. -/
-- Sketch: Their sum is at most twice the common bound.
theorem add_le_power_succ {B x y : ℤ} {k : ℕ}
    (hB : 2 ≤ B) (hx : x ≤ B ^ k) (hy : y ≤ B ^ k) :
    x + y ≤ B ^ (k + 1) := by
  calc
    _ ≤ B ^ k + B ^ k := add_le_add hx hy
    _ = 2 * B ^ k := by ring
    _ ≤ B * B ^ k := mul_le_mul_of_nonneg_right hB (pow_nonneg (by omega) _)
    _ = _ := by rw [pow_succ']

/-- Multiplication of nonnegative bounded quantities adds their power exponents. -/
-- Sketch: Multiply the two bounds and combine the powers.
theorem mul_le_power_add {B x y : ℤ} {j k : ℕ} (hB : 0 ≤ B)
    (hy0 : 0 ≤ y) (hx : x ≤ B ^ j) (hy : y ≤ B ^ k) :
    x * y ≤ B ^ (j + k) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy0 (pow_nonneg hB _)

end BlockFlow.Gen
