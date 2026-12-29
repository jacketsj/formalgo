import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Quadratic energy for finite vectors, with a bound on the change
under coordinatewise addition truncated at zero. -/

namespace Engine.Quadratic

open scoped BigOperators

section
variable {ι R : Type*} [Fintype ι] [Semiring R]

/-- Sum of squared coordinates. -/
def energy (w : ι → R) : R := ∑ i, (w i) ^ 2

/-- Sum of pairwise coordinate products. -/
def dot (w g : ι → R) : R := ∑ i, w i * g i

end

section
variable {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The square of each coordinate is bounded by the total energy. -/
theorem square_le_energy (w : ι → R) (i : ι) :
    (w i) ^ 2 ≤ energy w :=
  Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)

/-- A uniform bound on absolute coordinates bounds the total energy. -/
theorem energy_le_card {w : ι → R} {B : R} (bound : ∀ i, |w i| ≤ B) :
    energy w ≤ (Fintype.card ι : R) * B ^ 2 := by
  calc
    energy w ≤ ∑ _ : ι, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w i)) (bound i) 2
    _ = _ := by simp [nsmul_eq_mul]

/-- Truncating an updated coordinate at zero can only decrease its squared
value. The updated energy expands into the old energy, twice the dot
product and the increment's energy. -/
theorem step {w g w' : ι → R} (update : ∀ i, w' i = max 0 (w i + g i)) :
    energy w' ≤ energy w + 2 * dot w g + energy g := by
  calc
    energy w' ≤ ∑ i, (w i + g i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [update i]
      by_cases hi : 0 ≤ w i + g i
      · rw [max_eq_right hi]
      · rw [max_eq_left (le_of_not_ge hi), zero_pow (by decide)]
        exact sq_nonneg _
    _ = _ := by
      have each (i : ι) : (w i + g i) ^ 2 =
          (w i) ^ 2 + 2 * (w i * g i) + (g i) ^ 2 := by ring
      simp only [each, Finset.sum_add_distrib, ← Finset.mul_sum, energy, dot]

/-- A nonpositive inner product and bounded coordinate increments give a
uniform bound on the increase in energy. -/
theorem step_bound {w g w' : ι → R} {B : R}
    (update : ∀ i, w' i = max 0 (w i + g i))
    (opposed : dot w g ≤ 0) (bound : ∀ i, |g i| ≤ B) :
    energy w' ≤ energy w + (Fintype.card ι : R) * B ^ 2 := by
  calc
    energy w' ≤ energy w + 2 * dot w g + energy g := step update
    _ ≤ energy w + energy g :=
      add_le_add_left
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) opposed)) _
    _ ≤ _ := add_le_add_right (energy_le_card bound) _

/-- An upper bound on the energy gives an absolute bound on each
coordinate. -/
theorem coordinate_abs_le {w : ι → R} {b : R} (hb : 0 ≤ b) (h : energy w ≤ b ^ 2)
    (i : ι) : |w i| ≤ b :=
  abs_le_of_sq_le_sq ((square_le_energy w i).trans h) hb

/-- The absolute coordinate bound also bounds its signed value. -/
theorem coordinate_le {w : ι → R} {b : R} (hb : 0 ≤ b) (h : energy w ≤ b ^ 2)
    (i : ι) : w i ≤ b :=
  (le_abs_self _).trans (coordinate_abs_le hb h i)

end

/-- Natural subtraction after addition agrees with a signed update
truncated at zero. -/
theorem cast_truncated_add {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : Nat) : ((a + b - c : Nat) : R) = max 0 ((a : R) + b - c) := by
  by_cases h : c ≤ a + b
  · have hc : (c : R) ≤ (a : R) + b := by exact_mod_cast h
    rw [Nat.cast_sub h, Nat.cast_add, max_eq_right (sub_nonneg.mpr hc)]
  · have he : a + b ≤ c := by omega
    have hc : (a : R) + b ≤ (c : R) := by exact_mod_cast he
    rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero, max_eq_left (sub_nonpos.mpr hc)]

end Engine.Quadratic

