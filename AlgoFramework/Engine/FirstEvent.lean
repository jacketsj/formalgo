import Engine.EventBounds

/-! A first decisive event among independent draws gives a geometric
lower bound on the probability of success. -/

namespace Engine.Independent.Law

open scoped BigOperators
open Engine.Stochastic

variable {Ω : Type*} [Fintype Ω]

private theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [h]

/-- A decisive draw succeeds if it satisfies G. Earlier nondecisive draws
preserve any later success. -/
theorem probability_first (d : Law Ω) (n : Nat) (G B : Ω → Prop) (P : List Ω → Prop)
    (sub : ∀ x, G x → B x) (win : ∀ x xs, G x → P (x :: xs))
    (skip : ∀ x xs, ¬ B x → P xs → P (x :: xs)) :
    d.event G * opportunities (1 - d.event B) n ≤ d.probability n P := by
  classical
  have step (j : Nat) :
      d.event G + d.event (fun x => ¬ B x) * d.probability j P ≤
        d.probability (j + 1) P := by
    rw [probability_succ, event, event, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (d.nonneg x)
    change indicator (G x) + indicator (¬ B x) *
        d.average j (fun xs => indicator (P xs)) ≤
      d.average j (fun xs => indicator (P (x :: xs)))
    rw [← d.average_scale, ← d.average_const j (indicator (G x)), ← d.average_add]
    apply average_mono
    intro xs _
    by_cases hg : G x
    · simp [hg, sub x hg, win x xs hg]
    by_cases hb : B x
    · simpa [hg, hb] using indicator_nonneg (P (x :: xs))
    by_cases hp : P xs
    · simp [hg, hb, hp, skip x xs hb hp]
    · simpa [hg, hb, hp] using indicator_nonneg (P (x :: xs))
  rw [← eq_sub_of_add_eq' (d.event_complement B)]
  have hnonneg : 0 ≤ d.event (fun x => ¬ B x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (d.nonneg x) (indicator_nonneg _)
  induction n with
  | zero =>
    simpa using indicator_nonneg (P [])
  | succ n ih =>
    rw [opportunities_succ, mul_add, mul_one, mul_left_comm]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left ih hnonneg) _).trans (step n)

end Engine.Independent.Law

namespace Engine.Stochastic

/-- If the horizon times the decrement is at most one, the geometric
sum is at least half the horizon. -/
theorem opportunities_half_le {b : ℚ} {n : Nat} (hb : 0 ≤ b) (hu : b ≤ 1)
    (h : (n : ℚ) * b ≤ 1) : (n : ℚ) / 2 ≤ opportunities (1 - b) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h
    have hn : (n : ℚ) * b ≤ 1 := by linarith
    have hl := mul_le_mul_of_nonneg_left (ih hn) (sub_nonneg.mpr hu)
    rw [opportunities_succ, Nat.cast_succ]
    linarith

end Engine.Stochastic

namespace Engine.Independent.Law

open Engine.Stochastic

/-- If at most one decisive draw is expected, at least half the expected
number of favorable draws lower-bounds the success probability. -/
theorem probability_first_ge {Ω : Type*} [Fintype Ω] (d : Law Ω)
    (n : Nat) (G B : Ω → Prop) (P : List Ω → Prop)
    (sub : ∀ x, G x → B x)
    (win : ∀ x xs, G x → P (x :: xs))
    (skip : ∀ x xs, ¬ B x → P xs → P (x :: xs))
    (q : ℚ) (hq : q ≤ (n : ℚ) * d.event G) (hb : (n : ℚ) * d.event B ≤ 1) :
    q / 2 ≤ d.probability n P := by
  apply le_trans _ (d.probability_first n G B P sub win skip)
  have hg := opportunities_half_le (d.event_nonneg B) (d.event_le_one B) hb
  have h := mul_le_mul_of_nonneg_left hg (d.event_nonneg G)
  linarith

end Engine.Independent.Law
