import BlockFlow.Gen.GridCertificate.Range

/-!
# L7: specialized word sizes of the exact integer stopping test

At the chosen dyadic scale B the grid denominator is B¹⁰⁰,
the capacity is at most B, and even an arbitrary scalar
reply path has price numerators bounded by B¹⁴⁹. The forest
repair analysis bounds flow numerators by B¹⁵³ on the same
paths. All arithmetic intermediates, including both final
integer comparisons, then fit B³¹⁰.
-/

namespace BlockFlow.Gen.GridCertificate

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- Magnitude premises for the decision-specific integer
certificate. They are independent of feasibility. -/
structure Input.DecisionRange (a : Input n m) (B : ℤ) : Prop where
  two_le : 2 ≤ B
  edges : (m : ℤ) ≤ B
  denom : (a.denom : ℤ) ≤ B ^ 100
  entries : a.Range 1 B (B ^ 153) (B ^ 149)

/-- The generic reduced-gradient and slack bounds specialize
to B¹⁵¹ and B¹⁵⁴. -/
-- Sketch: Combine the denominator and price difference or flow
-- magnitude bounds, absorbing each addition into one extra power.
theorem Input.DecisionRange.factorBounds {a : Input n m} {B : ℤ}
    (h : a.DecisionRange B) :
    (a.denom : ℤ) * 1 + 2 * B ^ 149 ≤ B ^ 151 ∧
      (a.denom : ℤ) * B + B ^ 153 ≤ B ^ 154 := by
  have hB : 0 ≤ B := by linarith [h.two_le]
  have hB1 : 1 ≤ B := by linarith [h.two_le]
  have h2 : 2 * B ^ 149 ≤ B ^ 150 := by
    simpa only [two_mul] using add_le_power_succ h.two_le
      (le_rfl : B ^ 149 ≤ B ^ 149) le_rfl
  have hden := h.denom.trans (pow_le_pow_right₀ hB1 (by decide : 100 ≤ 150))
  have hU : (a.denom : ℤ) * B ≤ B ^ 101 := by
    calc
      _ ≤ B ^ 100 * B := mul_le_mul_of_nonneg_right h.denom hB
      _ = _ := (pow_succ B 100).symm
  constructor
  · rw [mul_one]
    exact add_le_power_succ h.two_le hden h2
  · exact add_le_power_succ h.two_le
      (hU.trans (pow_le_pow_right₀ hB1 (by decide))) le_rfl

/-- The per-edge certificate calculation has bounded gradient,
slack, two gap products and objective numerator. -/
-- Sketch: Apply the generic local arithmetic range theorems,
-- substituting factorBounds and adding exponents for products.
theorem Input.DecisionRange.edgeBounds {a : Input n m} {B : ℤ}
    (h : a.DecisionRange B) (e : Fin m) :
    |a.gradientNum e| ≤ B ^ 151 ∧
    |(a.denom : ℤ) * vectorFn a.upper e - vectorFn a.flow e| ≤ B ^ 154 ∧
    |a.gradientNum e * vectorFn a.flow e| ≤ B ^ 305 ∧
    |a.gradientNum e * ((a.denom : ℤ) * vectorFn a.upper e - vectorFn a.flow e)| ≤ B ^ 305 ∧
    |a.gapNum e| ≤ B ^ 305 ∧ |a.objectiveNum e| ≤ B ^ 153 := by
  have hB : 0 ≤ B := by linarith [h.two_le]
  obtain ⟨hg, hs⟩ := h.factorBounds
  have hS0 : 0 ≤ (a.denom : ℤ) * B + B ^ 153 := by positivity
  have hp : ((a.denom : ℤ) * 1 + 2 * B ^ 149) * ((a.denom : ℤ) * B + B ^ 153) ≤
      B ^ 305 := mul_le_power_add hB hS0 hg hs
  obtain ⟨hp1, hp2⟩ := h.entries.products hB e
  exact ⟨(h.entries.gradient e).trans hg, (h.entries.slack e).trans hs, hp1.trans hp,
    hp2.trans hp, (h.entries.gap hB e).trans hp, by simpa using h.entries.objective e⟩

/-- Every prefix of the second exact integer edge scan, starting
from zero, has bounded accumulated gap and objective sums. -/
-- Sketch: Multiply the per-edge bounds by at most m≤B terms.
theorem Input.DecisionRange.prefixBounds {a : Input n m} {B : ℤ}
    (h : a.DecisionRange B) (es : List (Fin m)) (hlen : es.length ≤ m) :
    |(sumFold a es ⟨0, 0⟩).value.gap| ≤ B ^ 306 ∧
      |(sumFold a es ⟨0, 0⟩).value.objective| ≤ B ^ 154 := by
  have hB : 0 ≤ B := by linarith [h.two_le]
  have hlen' : (es.length : ℤ) ≤ B := (by exact_mod_cast hlen : (es.length : ℤ) ≤ m).trans h.edges
  have hg (e : Fin m) := (h.edgeBounds e).2.2.2.2.1
  have ho (e : Fin m) := (h.edgeBounds e).2.2.2.2.2
  constructor
  · rw [sumFold_gap, zero_add]
    exact (absListSum_le _ _ hg es).trans
      (mul_le_power_add (j := 1) (k := 305) hB (pow_nonneg hB _) (by simpa) le_rfl)
  · rw [sumFold_objective, zero_add]
    exact (absListSum_le _ _ ho es).trans
      (mul_le_power_add (j := 1) (k := 153) hB (pow_nonneg hB _) (by simpa) le_rfl)

/-- All arithmetic in the final exact comparison has polynomial
magnitude, with the largest bound B³¹⁰.
The denominator square itself is bounded by B²⁰⁰. -/
-- Sketch: The current sums fit B³⁰⁶ and B¹⁵⁴; multiply the
-- objective by at most B¹⁰⁰, form the difference and scale by four.
theorem Input.DecisionRange.testBounds {a : Input n m} {B : ℤ}
    (h : a.DecisionRange B) :
    let r := (testPlan a).value
    |r.gap| ≤ B ^ 306 ∧ |r.objective| ≤ B ^ 154 ∧
      |2 * r.gap| ≤ B ^ 307 ∧ |(a.denom : ℤ) * r.objective| ≤ B ^ 254 ∧
      |r.excess| ≤ B ^ 308 ∧ |4 * r.excess| ≤ B ^ 310 ∧
      |2 * r.objective| ≤ B ^ 155 ∧ (a.denom : ℤ) ^ 2 ≤ B ^ 200 := by
  let s := (sumFold a (List.finRange m) ⟨0, 0⟩).value
  have hB : 0 ≤ B := by linarith [h.two_le]
  have hB1 : 1 ≤ B := by linarith [h.two_le]
  have hb2 : 2 * B ^ 306 ≤ B ^ 307 := by
    simpa only [two_mul] using add_le_power_succ h.two_le
      (le_rfl : B ^ 306 ≤ B ^ 306) le_rfl
  have hb2' : 2 * B ^ 154 ≤ B ^ 155 := by
    simpa only [two_mul] using add_le_power_succ h.two_le
      (le_rfl : B ^ 154 ≤ B ^ 154) le_rfl
  have hscaled : (a.denom : ℤ) * B ^ 154 ≤ B ^ 254 :=
    mul_le_power_add hB (pow_nonneg hB _) h.denom le_rfl
  have hsum : 2 * B ^ 306 + (a.denom : ℤ) * B ^ 154 ≤ B ^ 308 :=
    add_le_power_succ h.two_le hb2
      (hscaled.trans (pow_le_pow_right₀ hB1 (by decide)))
  have h4 : 4 ≤ B ^ 2 := by nlinarith only [h.two_le, sq_nonneg (B - 2)]
  have h4sum : 4 * (2 * B ^ 306 + (a.denom : ℤ) * B ^ 154) ≤ B ^ 310 :=
    mul_le_power_add hB (by positivity) h4 hsum
  obtain ⟨hg, ho⟩ := h.prefixBounds (List.finRange m) (by simp)
  change |s.gap| ≤ _ at hg
  change |s.objective| ≤ _ at ho
  obtain ⟨hg2, hos, he, he4, ho2⟩ := finish_range a.denom s hg ho
  have hden2 : (a.denom : ℤ) ^ 2 ≤ B ^ 200 := by
    calc
      _ ≤ (B ^ 100) ^ 2 := pow_le_pow_left₀ (Int.natCast_nonneg _) h.denom _
      _ = _ := by rw [← pow_mul]
  exact ⟨hg, ho, hg2.trans hb2, hos.trans hscaled, he.trans hsum, he4.trans h4sum,
    ho2.trans hb2', hden2⟩

end BlockFlow.Gen.GridCertificate
