import BlockFlow.Gen.GridCertificate.IntegerPlan
import BlockFlow.Gen.IntegerRange

/-!
# Intermediate integer magnitudes of the exact certificate

The per-edge reduced-gradient numerator is a product of the
denominator and cost, minus a price difference. Its two gap
products have one scaled slack factor or flow factor. The
running sums and the final integer comparisons remain bounded
for arbitrary integer inputs, without assuming feasibility or
exact scalar rounding.
-/

namespace BlockFlow.Gen.GridCertificate

open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {n m : ℕ}

/-- Uniform magnitude bounds for the stored certificate data. -/
structure Input.Range (a : Input n m) (C H M Q : ℤ) : Prop where
  cost : ∀ e, |vectorFn a.cost e| ≤ C
  upper : ∀ e, |vectorFn a.upper e| ≤ H
  flow : ∀ e, |vectorFn a.flow e| ≤ M
  price : ∀ v, |vectorFn a.price v| ≤ Q

/-- The intermediate price difference has magnitude at most 2Q. -/
-- Sketch: Apply the triangle inequality for subtraction.
theorem Input.Range.priceDiff {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (e : Fin m) :
    |vectorFn a.price (a.graph.graph.dst e) -
      vectorFn a.price (a.graph.graph.src e)| ≤ 2 * Q := by
  have h1 := h.price (a.graph.graph.dst e)
  have h2 := h.price (a.graph.graph.src e)
  exact (abs_sub _ _).trans (by omega)

/-- The denominator-scaled cost is bounded by μC. -/
-- Sketch: The natural denominator has nonnegative integer cast.
theorem Input.Range.scaledCost {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (e : Fin m) :
    |(a.denom : ℤ) * vectorFn a.cost e| ≤ (a.denom : ℤ) * C := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.cost e) (Int.natCast_nonneg _)

/-- Each reduced-gradient numerator is bounded by μC+2Q. -/
-- Sketch: Bound the two terms of the subtraction.
theorem Input.Range.gradient {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (e : Fin m) :
    |a.gradientNum e| ≤ (a.denom : ℤ) * C + 2 * Q := by
  unfold Input.gradientNum
  exact (abs_sub _ _).trans (add_le_add (h.scaledCost e) (h.priceDiff e))

/-- The exact scaled upper capacity is bounded by μH. -/
-- Sketch: Multiply the upper magnitude by the nonnegative denominator.
theorem Input.Range.scaledUpper {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (e : Fin m) :
    |(a.denom : ℤ) * vectorFn a.upper e| ≤ (a.denom : ℤ) * H := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.upper e) (Int.natCast_nonneg _)

/-- The intermediate slack numerator is bounded by μH+M. -/
-- Sketch: Subtracting a flow numerator adds at most its magnitude.
theorem Input.Range.slack {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (e : Fin m) :
    |(a.denom : ℤ) * vectorFn a.upper e - vectorFn a.flow e| ≤
      (a.denom : ℤ) * H + M :=
  (abs_sub _ _).trans (add_le_add (h.scaledUpper e) (h.flow e))

/-- Both intermediate products forming the gap maximum satisfy
the same magnitude estimate. -/
-- Sketch: Multiply the gradient and flow/slack bounds, using
-- nonnegativity of the absolute values.
theorem Input.Range.products {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (hH : 0 ≤ H) (e : Fin m) :
    |a.gradientNum e * vectorFn a.flow e| ≤
      ((a.denom : ℤ) * C + 2 * Q) * ((a.denom : ℤ) * H + M) ∧
    |a.gradientNum e * ((a.denom : ℤ) * vectorFn a.upper e - vectorFn a.flow e)| ≤
      ((a.denom : ℤ) * C + 2 * Q) * ((a.denom : ℤ) * H + M) := by
  have hG : 0 ≤ (a.denom : ℤ) * C + 2 * Q := (abs_nonneg _).trans (h.gradient e)
  have hU : 0 ≤ (a.denom : ℤ) * H := mul_nonneg (Int.natCast_nonneg _) hH
  constructor
  · rw [abs_mul]
    exact mul_le_mul (h.gradient e) ((h.flow e).trans (by omega)) (abs_nonneg _) hG
  · rw [abs_mul]
    exact mul_le_mul (h.gradient e) (h.slack e) (abs_nonneg _) hG

/-- Each gap numerator is bounded by (μC+2Q)(μH+M). -/
-- Sketch: The maximum is one of the two bounded signed products.
theorem Input.Range.gap {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (hH : 0 ≤ H) (e : Fin m) :
    |a.gapNum e| ≤ ((a.denom : ℤ) * C + 2 * Q) * ((a.denom : ℤ) * H + M) := by
  obtain ⟨hf, hs⟩ := h.products hH e
  simp only [Input.gapNum, max_def]
  split
  · simpa only [abs_neg] using hs
  · exact hf

/-- Each objective numerator is bounded by CM. -/
-- Sketch: Multiply the two individual absolute-value bounds.
theorem Input.Range.objective {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (e : Fin m) :
    |a.objectiveNum e| ≤ C * M := by
  unfold Input.objectiveNum
  rw [abs_mul]
  exact mul_le_mul (h.cost e) (h.flow e) (abs_nonneg _) ((abs_nonneg _).trans (h.cost e))

/-- Every prefix of the actual accumulation scan obeys the
sum-of-magnitudes bound (including a supplied initial accumulator). -/
-- Sketch: The fold's value is the corresponding list sum.
theorem Input.Range.sumFold {a : Input n m} {C H M Q : ℤ}
    (h : a.Range C H M Q) (hH : 0 ≤ H) (es : List (Fin m)) (s : Sums) :
    |(sumFold a es s).value.gap| ≤
      |s.gap| + es.length * (((a.denom : ℤ) * C + 2 * Q) * ((a.denom : ℤ) * H + M)) ∧
    |(sumFold a es s).value.objective| ≤ |s.objective| + es.length * (C * M) := by
  constructor
  · rw [sumFold_gap]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (absListSum_le _ _ (h.gap hH) es))
  · rw [sumFold_objective]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (absListSum_le _ _ h.objective es))

/-- The final doubled gap, scaled objective, excess comparison and
objective comparison have magnitudes controlled by the two sums.
This includes all arithmetic intermediates of finish. -/
-- Sketch: Multiply the initial bounds by the indicated constants
-- and denominator, then use the triangle inequality on the excess.
theorem finish_range (μ : ℕ) (s : Sums) {A B : ℤ}
    (hg : |s.gap| ≤ A) (ho : |s.objective| ≤ B) :
    |2 * s.gap| ≤ 2 * A ∧
    |(μ : ℤ) * s.objective| ≤ (μ : ℤ) * B ∧
    |(finish μ s).excess| ≤ 2 * A + (μ : ℤ) * B ∧
    |4 * (finish μ s).excess| ≤ 4 * (2 * A + (μ : ℤ) * B) ∧
    |2 * s.objective| ≤ 2 * B := by
  have h1 : |2 * s.gap| ≤ 2 * A := by
    rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))]
    exact mul_le_mul_of_nonneg_left hg (by decide)
  have h2 : |(μ : ℤ) * s.objective| ≤ (μ : ℤ) * B := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left ho (Int.natCast_nonneg _)
  have h3 : |(finish μ s).excess| ≤ 2 * A + (μ : ℤ) * B :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (4 : ℤ))]
    exact mul_le_mul_of_nonneg_left h3 (by decide)
  · rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))]
    exact mul_le_mul_of_nonneg_left ho (by decide)

end BlockFlow.Gen.GridCertificate
