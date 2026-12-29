import Mathlib

/-!
# Shared rational denominators for sparse arithmetic

A common denominator is an arithmetic invariant rather than a
materialized table. Reduced rational additions can never introduce
a larger denominator than the common one (even over a long sparse
sum). Multiplication combines the two denominators; division by a
fixed integer introduces only that integer. This controls sparse
accumulators independently of their incidence or row count.
-/

namespace BlockFlow.Gen

/-- Reduced denominators divide the declared common denominator. -/
def Denom (D : ℕ) (q : ℚ) : Prop := q.den ∣ D

namespace Denom

variable {D E : ℕ} {a b : ℚ}

-- Sketch: Divisibility is transitive when enlarging the grid.
theorem mono (ha : Denom D a) (h : D ∣ E) : Denom E a := ha.trans h

-- Sketch: Integers have denominator one.
theorem intCast (z : ℤ) (D : ℕ) : Denom D (z : ℚ) := by simp [Denom]

theorem natCast (z D : ℕ) : Denom D (z : ℚ) := by simp [Denom]

theorem zero (D : ℕ) : Denom D 0 := natCast 0 D

theorem one (D : ℕ) : Denom D 1 := natCast 1 D

-- Sketch: Negation keeps the denominator and absolute value is
-- either the original rational or its negation.
theorem neg (ha : Denom D a) : Denom D (-a) := by simpa [Denom] using ha

theorem abs (ha : Denom D a) : Denom D |a| := by
  rcases le_total 0 a with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact ha.neg

-- Sketch: Addition and subtraction have reduced denominator
-- dividing the least common multiple of the two operands.
theorem add (ha : Denom D a) (hb : Denom D b) : Denom D (a + b) :=
  (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb)

theorem sub (ha : Denom D a) (hb : Denom D b) : Denom D (a - b) :=
  (Rat.sub_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb)

-- Sketch: The reduced product denominator divides the product
-- of the two common denominators.
theorem mul (ha : Denom D a) (hb : Denom E b) : Denom (D * E) (a * b) :=
  (Rat.mul_den_dvd a b).trans (Nat.mul_dvd_mul ha hb)

-- Sketch: Comparisons select an existing operand without new arithmetic.
theorem min (ha : Denom D a) (hb : Denom D b) : Denom D (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem max (ha : Denom D a) (hb : Denom D b) : Denom D (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

-- Sketch: Every prefix sum stays on the same grid, independently
-- of how many terms occur.
theorem list_sum {xs : List ℚ} (h : ∀ q ∈ xs, Denom D q) : Denom D xs.sum := by
  induction xs with
  | nil => exact zero _
  | cons a xs ih => exact (h a (by simp)).add (ih fun q hq => h q (List.mem_cons_of_mem a hq))

-- Sketch: Finite set summation preserves exactly the same denominator.
theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Denom D (f i)) :
    Denom D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero D
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

-- Sketch: Powers multiply the common denominator at most once
-- per multiplication.
theorem pow (ha : Denom D a) (k : ℕ) : Denom (D ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using one 1
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul ha

-- Sketch: A rational written as an integer divided by D has
-- reduced denominator dividing D.
theorem frac (i : ℤ) (D : ℕ) : Denom D ((i : ℚ) / (D : ℚ)) := by
  rw [Denom, ← Int.natCast_dvd_natCast]
  simpa [Rat.divInt_eq_div] using Rat.den_dvd i (D : ℤ)

-- Sketch: Multiplying a reduced numerator by the integer ratio
-- between the common and reduced denominators realizes the grid.
theorem exists_integer (ha : Denom D a) (hD : 0 < D) : ∃ z : ℤ, a = (z : ℚ) / D := by
  obtain ⟨k, hk⟩ := ha
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
  refine ⟨a.num * (k : ℤ), ?_⟩
  rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ (by exact_mod_cast hk0)]
  exact a.num_div_den.symm

-- Sketch: Division by a natural constant is multiplication by
-- its reciprocal, which itself has grid k.
theorem div_nat (ha : Denom D a) (k : ℕ) : Denom (D * k) (a / k) := by
  rw [div_eq_mul_inv]
  exact ha.mul (by simpa [one_div] using frac 1 k)

-- Sketch: A reduced fraction's denominator is no larger than
-- a positive common denominator.
theorem den_le (ha : Denom D a) (hD : 0 < D) : a.den ≤ D := Nat.le_of_dvd hD ha

end Denom

end BlockFlow.Gen
