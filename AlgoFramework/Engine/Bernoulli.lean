import Engine.Chance

/-! Count the occurrence of a fixed event in independent draws and bound
the probability of no occurrences or a large count. -/

namespace Engine.Independent.Law

open scoped BigOperators

section
variable {Ω : Type*} (P : Ω → Prop) [DecidablePred P]

/-- The number of draws satisfying a predicate. -/
def hits (xs : List Ω) : Nat := xs.countP (fun x => decide (P x))

@[simp] theorem hits_nil : hits P [] = 0 := rfl

@[simp] theorem hits_cons (x : Ω) (xs : List Ω) :
    hits P (x :: xs) = if P x then hits P xs + 1 else hits P xs := by
  by_cases hx : P x <;> simp [hits, hx]

theorem hits_eq_zero (xs : List Ω) :
    hits P xs = 0 ↔ ∀ x ∈ xs, ¬ P x := by
  simp [hits, List.countP_eq_zero]

end

variable {Ω : Type*} [Fintype Ω] (d : Law Ω) (P : Ω → Prop) [DecidablePred P]

/-- The chance that no draw satisfies the predicate is the product of
the individual chances of missing it. -/
theorem no_hits (n : Nat) :
    d.probability n (fun xs => hits P xs = 0) = (1 - d.event P) ^ n := by
  have each (xs : List Ω) :
      indicator (hits P xs = 0) = (xs.map fun x => indicator (¬ P x)).prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : P x <;> simp [hx, ih]
  simp only [probability, each, average_prod]
  change d.event (fun x => ¬ P x) ^ n = _
  rw [eq_sub_of_add_eq' (d.event_complement P)]

/-- The expectation of two raised to the hit count factors into one
identical single-draw expectation per draw. -/
theorem hits_moment (n : Nat) :
    d.average n (fun xs => (2 : ℚ) ^ hits P xs) = (1 + d.event P) ^ n := by
  have each (xs : List Ω) :
      (2 : ℚ) ^ hits P xs = (xs.map fun x => 1 + indicator (P x)).prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : P x <;> norm_num [hx, pow_succ', ih]
  simp only [each, average_prod, mul_add, mul_one, Finset.sum_add_distrib, d.total, event]

/-- The exponential moment bounds the probability of attaining a given
number of hits. -/
theorem hits_tail (n k : Nat) :
    d.probability n (fun xs => k ≤ hits P xs) ≤ (1 + d.event P) ^ n / 2 ^ k := by
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ k), ← d.hits_moment P n,
    mul_comm, probability, ← d.average_scale]
  apply average_mono
  intro xs _
  by_cases hx : k ≤ hits P xs
  · simp only [indicator_true hx, mul_one]
    exact pow_le_pow_right₀ (by norm_num) hx
  · simp [hx]

end Engine.Independent.Law

