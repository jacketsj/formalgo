import Engine.Independent

open scoped BigOperators
open Engine.Independent

namespace Workshop.Moment

variable {Ω : Type*}

def hits (hit : Ω → Bool) (xs : List Ω) : ℕ := (xs.filter hit).length

variable [Fintype Ω]

def hitProbability (d : Law Ω) (hit : Ω → Bool) : ℚ :=
  ∑ x, d.mass x * (if hit x then 1 else 0)

omit [Fintype Ω] in
private theorem power_eq_prod (hit : Ω → Bool) (xs : List Ω) :
    (2 : ℚ) ^ hits hit xs = (xs.map fun x => if hit x then (2 : ℚ) else 1).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : hit x <;>
      simp [hits, h, pow_succ', ← ih]

theorem average_power (d : Law Ω) (hit : Ω → Bool) (T : ℕ) :
    d.average T (fun xs => (2 : ℚ) ^ hits hit xs) = (1 + hitProbability d hit) ^ T := by
  simp only [power_eq_prod, d.average_prod]
  congr 1
  calc
    (∑ x, d.mass x * (if hit x then (2 : ℚ) else 1)) =
        ∑ x, (d.mass x + d.mass x * (if hit x then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro x _
          cases hit x <;> simp; ring
    _ = 1 + hitProbability d hit := by rw [Finset.sum_add_distrib, d.total, hitProbability]

def tailProbability (d : Law Ω) (hit : Ω → Bool) (T B : ℕ) : ℚ :=
  d.average T (fun xs => if B < hits hit xs then 1 else 0)

theorem tail_le_average_power (d : Law Ω) (hit : Ω → Bool) (T B : ℕ) :
    tailProbability d hit T B ≤ d.average T (fun xs => (2 : ℚ) ^ hits hit xs) / 2 ^ (B + 1) := by
  have hden : 0 < (2 : ℚ) ^ (B + 1) := by positivity
  apply (le_div_iff₀ hden).2
  rw [tailProbability, mul_comm, ← d.average_scale]
  apply Law.average_mono
  intro xs _
  by_cases h : B < hits hit xs
  · rw [if_pos h, mul_one]
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
  · rw [if_neg h, mul_zero]
    positivity

theorem tail_le (d : Law Ω) (hit : Ω → Bool) (T B : ℕ) :
    tailProbability d hit T B ≤ (1 + hitProbability d hit) ^ T / 2 ^ (B + 1) := by
  rw [← average_power]
  exact tail_le_average_power d hit T B

end Workshop.Moment
