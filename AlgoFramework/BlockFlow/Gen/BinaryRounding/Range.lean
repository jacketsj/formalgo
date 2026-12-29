import BlockFlow.Gen.BinaryRounding.EulerRound
import BlockFlow.Gen.IntegerRange

/-!
# G6b: intermediate integer ranges on all rounding inputs

Euler marks take values zero or ±1. Each even-numerator
adjustment therefore increases the magnitude by at most one,
and halving keeps it within the original bound when that
bound is at least one. The signed-cost accumulation is
bounded by the sum of cost magnitudes. These statements
apply without feasibility assumptions, including arbitrary
scalar reply paths entering the integral decision routine.
-/

namespace BlockFlow.Gen.BinaryRounding

open Engine Engine.Library

variable {n m : ℕ}

/-- Every signed Euler mark has magnitude at most one. -/
-- Sketch: Inspect the three possible marks.
theorem signed_abs_le_one (marks : Euler.Marks m) (e : Fin m) :
    |Euler.signed marks e| ≤ 1 := by
  unfold Euler.signed
  cases h : marks[e.val] with
  | none => simp [Euler.markSign]
  | some b => cases b <;> simp [Euler.markSign]

/-- Each signed-cost prefix fits its initial magnitude plus the
sum of the visited costs' magnitude bounds. -/
-- Sketch: Apply the three-valued mark bound to each list term.
theorem signedCostFold_range (cost : Vector ℤ m) (marks : Euler.Marks m)
    (es : List (Fin m)) (acc C : ℤ) (hc : ∀ e, |vectorFn cost e| ≤ C) :
    |(signedCostFold cost marks es acc).value| ≤ |acc| + es.length * C := by
  rw [signedCostFold_value]
  refine (abs_add_le _ _).trans (add_le_add le_rfl (absListSum_le _ C ?_ es))
  intro e
  rw [abs_mul]
  have hC := (abs_nonneg (vectorFn cost e)).trans (hc e)
  exact (mul_le_mul (hc e) (signed_abs_le_one marks e) (abs_nonneg _) hC).trans_eq (mul_one _)

/-- The actual even adjustment produces only values of magnitude
at most C+1 when the input entries fit C. -/
-- Sketch: The selected orientation or reversal contributes at
-- most one to each entry's magnitude.
theorem roundEvenPlan_range (x : Euler.Input n m) (cost N : Vector ℤ m)
    (C : ℤ) (h : ∀ e, |vectorFn N e| ≤ C) :
    ∀ e, |vectorFn (roundEvenPlan x cost N).value e| ≤ C + 1 := by
  intro e
  rw [roundEvenPlan_entry]
  refine (abs_add_le _ _).trans (add_le_add (h e) ?_)
  rw [abs_mul]
  split <;> simpa using signed_abs_le_one (Euler.orient (oddInput x N)) e

/-- After division by two the numerator still fits its original
uniform magnitude bound, even for arbitrary signed inputs. -/
-- Sketch: The predivision value is between −C−1 and C+1;
-- for integer C≥1 its Euclidean half fits between −C and C.
theorem roundPassPlan_range (x : Euler.Input n m) (cost N : Vector ℤ m)
    (C : ℤ) (hC : 1 ≤ C) (h : ∀ e, |vectorFn N e| ≤ C) :
    ∀ e, |vectorFn (roundPassPlan x cost N).value e| ≤ C := by
  intro e
  have hh := abs_le.mp (roundEvenPlan_range x cost N C h e)
  have he : vectorFn (roundPassPlan x cost N).value e =
      vectorFn (roundEvenPlan x cost N).value e / 2 := by
    simp [roundPassPlan, halvePlan, vectorPlan_value, vectorFn]
  rw [he, abs_le]
  omega

/-- Every number of complete binary passes preserves the common
magnitude bound. Thus any prefix and all intermediate even
adjustments are bounded independently of the bit count. -/
-- Sketch: Apply the one-pass result and recurse.
theorem roundBitsPlan_range (x : Euler.Input n m) (cost : Vector ℤ m)
    (b : ℕ) (N : Vector ℤ m) (C : ℤ) (hC : 1 ≤ C)
    (h : ∀ e, |vectorFn N e| ≤ C) :
    ∀ e, |vectorFn (roundBitsPlan x cost b N).value e| ≤ C := by
  induction b generalizing N with
  | zero => exact h
  | succ b ih => exact ih _ (roundPassPlan_range x cost N C hC h)

end BlockFlow.Gen.BinaryRounding
