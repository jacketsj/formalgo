import Engine.Concentration
import Engine.FirstEvent

/-! A single good decisive draw, with every other draw nondecisive, gives
a lower bound on success. The other draws may occur on either side. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

private theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [h]

/-- An event with one good decisive draw and no other decisive draws
contributes its probability to success. -/
theorem probability_unique (d : Law Ω) (n : Nat) (G B : Ω → Prop) (P : List Ω → Prop)
    (sub : ∀ x, G x → B x)
    (win : ∀ x xs, G x → (∀ y ∈ xs, ¬ B y) → P (x :: xs))
    (skip : ∀ x xs, ¬ B x → P xs → P (x :: xs)) :
    (n : ℚ) * d.event G * (1 - d.event B) ^ (n - 1) ≤ d.probability n P := by
  classical
  let clear (xs : List Ω) : Prop := ∀ y ∈ xs, ¬ B y
  have hc (j : Nat) : d.probability j clear = (1 - d.event B) ^ j := by
    have he : clear = fun xs => hits B xs = 0 := by
      funext xs
      exact propext (hits_eq_zero B xs).symm
    rw [he, d.no_hits]
  have step (j : Nat) :
      d.event G * d.probability j clear +
        d.event (fun x => ¬ B x) * d.probability j P ≤ d.probability (j + 1) P := by
    rw [probability_succ, event, event, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    simp only [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (d.nonneg x)
    change indicator (G x) * d.average j (fun xs => indicator (clear xs)) +
        indicator (¬ B x) * d.average j (fun xs => indicator (P xs)) ≤
      d.average j (fun xs => indicator (P (x :: xs)))
    rw [← d.average_scale, ← d.average_scale, ← d.average_add]
    apply average_mono
    intro xs _
    by_cases hg : G x
    · by_cases hclear : clear xs
      · simp [hg, sub x hg, hclear, win x xs hg hclear]
      · simpa [hg, sub x hg, hclear] using indicator_nonneg (P (x :: xs))
    by_cases hb : B x
    · simpa [hg, hb] using indicator_nonneg (P (x :: xs))
    by_cases hp : P xs
    · simp [hg, hb, hp, skip x xs hb hp]
    · simpa [hg, hb, hp] using indicator_nonneg (P (x :: xs))
  have hnonneg : 0 ≤ 1 - d.event B := sub_nonneg.mpr (d.event_le_one B)
  induction n with
  | zero => simpa using d.probability_nonneg 0 P
  | succ n ih =>
    have hs := step n
    rw [hc, eq_sub_of_add_eq' (d.event_complement B)] at hs
    have hrec := add_le_add_right (mul_le_mul_of_nonneg_left ih hnonneg)
      (d.event G * (1 - d.event B) ^ n)
    apply le_trans _ hs
    apply le_trans _ hrec
    apply le_of_eq
    cases n with
    | zero => simp
    | succ j => simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ]; ring

/-- If the total decrement is at most one, the probability of missing
on all but one draw is at least a quarter. -/
theorem quarter_le_miss_power {p : ℚ} {n : Nat} (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : (n : ℚ) * p ≤ 1) : 1 / 4 ≤ (1 - p) ^ (n - 1) := by
  let l := (n - 1) / 2
  let r := n - 1 - l
  have hhalf (k : Nat) (hk : 2 * k ≤ n) : (1 : ℚ) / 2 ≤ (1 - p) ^ k := by
    have hc : (2 : ℚ) * k ≤ n := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right hc hp
    have hb := one_add_mul_le_pow (a := -p) (by linarith) k
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
    linarith
  have hl := hhalf l (by dsimp [l]; omega)
  have hr := hhalf r (by dsimp [r, l]; omega)
  have he : n - 1 = l + r := by dsimp [r, l]; omega
  rw [he, pow_add]
  norm_num at hl hr ⊢
  have hmul := mul_le_mul hl hr (by norm_num : (0 : ℚ) ≤ 1 / 2)
    (pow_nonneg (sub_nonneg.mpr hu) l)
  norm_num at hmul
  exact hmul

/-- If decisive draws have expected count at most one, the isolated good
contribution is at least a quarter of the expected good count. -/
theorem probability_unique_ge (d : Law Ω) (n : Nat) (G B : Ω → Prop) (P : List Ω → Prop)
    (sub : ∀ x, G x → B x)
    (win : ∀ x xs, G x → (∀ y ∈ xs, ¬ B y) → P (x :: xs))
    (skip : ∀ x xs, ¬ B x → P xs → P (x :: xs))
    (q : ℚ) (hq : q ≤ (n : ℚ) * d.event G) (hb : (n : ℚ) * d.event B ≤ 1) :
    q / 4 ≤ d.probability n P := by
  have hp := quarter_le_miss_power (d.event_nonneg B) (d.event_le_one B) hb
  calc
    q / 4 ≤ ((n : ℚ) * d.event G) / 4 := by linarith
    _ = ((n : ℚ) * d.event G) * (1 / 4) := by ring
    _ ≤ (n : ℚ) * d.event G * (1 - d.event B) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) (d.event_nonneg G))
    _ ≤ d.probability n P := d.probability_unique n G B P sub win skip

end Engine.Independent.Law
