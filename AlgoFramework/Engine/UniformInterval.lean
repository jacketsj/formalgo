import Engine.Chance
import Mathlib.Data.Fintype.Fin

/-! Counting an initial interval in a uniform finite draw also computes
the probability of a threshold depending on a separate independent draw. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {D n : Nat} [NeZero D]

/-- Exactly `k` of the `D` possible draws lie below a threshold `k ≤ D`. -/
theorem uniform_interval (k : Nat) (h : k ≤ D) :
    (uniform (Fin D)).event (fun i => i.val < k) = (k : ℚ) / D := by
  rw [uniform_event]
  simp [Fin.card_filter_val_lt, min_eq_right h]

/-- The probability of an initial interval whose length is determined by
another independent draw is the mass-weighted average of its lengths. -/
theorem product_interval {Ω : Type*} [Fintype Ω] (d : Law Ω) (f : Ω → Nat)
    (h : ∀ x, f x ≤ D) :
    (d.product (uniform (Fin D))).event (fun z => z.2.val < f z.1) =
      ∑ x, d.mass x * ((f x : ℚ) / D) := by
  rw [event, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [product_mass, mul_assoc, ← Finset.mul_sum]
  rw [← event, uniform_interval (f x) (h x)]

variable [NeZero n]

/-- For two uniform independent draws, the favorable cardinality is the
sum of the interval lengths. -/
theorem uniform_product_interval (f : Fin n → Nat) (h : ∀ x, f x ≤ D) :
    ((uniform (Fin n)).product (uniform (Fin D))).event (fun z => z.2.val < f z.1) =
      (∑ x, (f x : ℚ)) / ((n : ℚ) * D) := by
  rw [product_interval _ f h]
  simp only [uniform_mass, Fintype.card_fin]
  calc
    _ = ∑ x : Fin n, (f x : ℚ) / ((n : ℚ) * D) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [Finset.sum_div]

/-- A natural upper bound on the sum of interval lengths bounds the
corresponding uniform product probability. -/
theorem uniform_product_interval_le (f : Fin n → Nat) (h : ∀ x, f x ≤ D)
    (k : Nat) (bound : ∑ x, f x ≤ k) :
    ((uniform (Fin n)).product (uniform (Fin D))).event (fun z => z.2.val < f z.1) ≤
      (k : ℚ) / ((n : ℚ) * D) := by
  rw [uniform_product_interval f h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast bound

/-- A natural lower bound on the sum gives the reverse probability bound. -/
theorem le_uniform_product_interval (f : Fin n → Nat) (h : ∀ x, f x ≤ D)
    (k : Nat) (bound : k ≤ ∑ x, f x) :
    (k : ℚ) / ((n : ℚ) * D) ≤
      ((uniform (Fin n)).product (uniform (Fin D))).event (fun z => z.2.val < f z.1) := by
  rw [uniform_product_interval f h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast bound

/-- A rational upper bound can be certified entirely by a natural
cross-multiplication inequality. -/
theorem uniform_product_interval_le_ratio (f : Fin n → Nat) (h : ∀ x, f x ≤ D)
    (a b : Nat) [NeZero b] (bound : (∑ x, f x) * b ≤ a * (n * D)) :
    ((uniform (Fin n)).product (uniform (Fin D))).event (fun z => z.2.val < f z.1) ≤
      (a : ℚ) / b := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  rw [uniform_product_interval f h, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast bound

/-- The corresponding rational lower bound by natural cross multiplication. -/
theorem le_uniform_product_interval_ratio (f : Fin n → Nat) (h : ∀ x, f x ≤ D)
    (a b : Nat) [NeZero b] (bound : a * (n * D) ≤ (∑ x, f x) * b) :
    (a : ℚ) / b ≤
      ((uniform (Fin n)).product (uniform (Fin D))).event (fun z => z.2.val < f z.1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  rw [uniform_product_interval f h, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast bound

end Engine.Independent.Law
