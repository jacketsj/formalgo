import Engine.Chance

/-! Elementary bounds for finite event probabilities and the probability
of simultaneous conditions on a fixed-length sequence of draws. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

private theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [h]

private theorem indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  classical
  by_cases hp : P
  · simp [hp, h hp]
  · simpa [hp] using indicator_nonneg Q

theorem event_nonneg (d : Law Ω) (P : Ω → Prop) : 0 ≤ d.event P :=
  Finset.sum_nonneg fun x _ => mul_nonneg (d.nonneg x) (indicator_nonneg (P x))

theorem event_le_one (d : Law Ω) (P : Ω → Prop) : d.event P ≤ 1 := by
  rw [← d.event_complement P]
  exact le_add_of_nonneg_right (d.event_nonneg (fun x => ¬ P x))

theorem event_mono (d : Law Ω) {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    d.event P ≤ d.event Q :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (indicator_mono (h x)) (d.nonneg x)

theorem probability_nonneg (d : Law Ω) (n : Nat) (P : List Ω → Prop) :
    0 ≤ d.probability n P := by
  rw [← d.average_const n 0]
  exact d.average_mono n (fun xs _ => indicator_nonneg (P xs))

theorem probability_le_one (d : Law Ω) (n : Nat) (P : List Ω → Prop) :
    d.probability n P ≤ 1 := by
  rw [← d.probability_complement n P]
  exact le_add_of_nonneg_right (d.probability_nonneg n (fun xs => ¬ P xs))

/-- Only lists of the prescribed length occur in the probability. -/
theorem probability_mono (d : Law Ω) (n : Nat) {P Q : List Ω → Prop}
    (h : ∀ xs, xs.length = n → P xs → Q xs) : d.probability n P ≤ d.probability n Q :=
  d.average_mono n (fun xs hx => indicator_mono (h xs hx))

/-- The union of two events has probability at most the sum of their probabilities. -/
theorem probability_or_le (d : Law Ω) (n : Nat) (P Q : List Ω → Prop) :
    d.probability n (fun xs => P xs ∨ Q xs) ≤ d.probability n P + d.probability n Q := by
  unfold probability
  rw [← d.average_add]
  apply d.average_mono n
  intro xs _
  classical
  by_cases hp : P xs <;> by_cases hq : Q xs <;> simp [hp, hq]

/-- Finite union bound for events on a common sample. -/
theorem probability_exists_le {ι : Type*} (d : Law Ω) (n : Nat) (s : Finset ι)
    (P : ι → List Ω → Prop) :
    d.probability n (fun xs => ∃ i ∈ s, P i xs) ≤ ∑ i ∈ s, d.probability n (P i) := by
  unfold probability
  rw [← d.average_sum]
  apply d.average_mono n
  intro xs _
  classical
  by_cases hit : ∃ i ∈ s, P i xs
  · rw [indicator_true hit]
    obtain ⟨i, hi, hp⟩ := hit
    have h := Finset.single_le_sum (f := fun j => indicator (P j xs))
      (fun j _ => indicator_nonneg (P j xs)) hi
    simpa [hp] using h
  · rw [indicator_false hit]
    exact Finset.sum_nonneg fun i _ => indicator_nonneg (P i xs)

/-- If every condition has failure probability at most `err`, all of them
hold simultaneously with probability at least `1 - s.card * err`. -/
theorem probability_forall_ge {ι : Type*} (d : Law Ω) (n : Nat) (s : Finset ι)
    (P : ι → List Ω → Prop) (err : ℚ)
    (bad : ∀ i ∈ s, d.probability n (fun xs => ¬ P i xs) ≤ err) :
    1 - s.card * err ≤ d.probability n (fun xs => ∀ i ∈ s, P i xs) := by
  classical
  have hfail : d.probability n (fun xs => ¬ ∀ i ∈ s, P i xs) ≤ s.card * err := by
    calc
      _ ≤ d.probability n (fun xs => ∃ i ∈ s, ¬ P i xs) :=
        d.probability_mono n (fun xs _ hx => by push Not at hx; exact hx)
      _ ≤ ∑ i ∈ s, d.probability n (fun xs => ¬ P i xs) :=
        d.probability_exists_le n s (fun i xs => ¬ P i xs)
      _ ≤ ∑ _i ∈ s, err := Finset.sum_le_sum bad
      _ = _ := by simp
  apply sub_le_iff_le_add.mpr
  calc
    1 = d.probability n (fun xs => ∀ i ∈ s, P i xs) +
        d.probability n (fun xs => ¬ ∀ i ∈ s, P i xs) := (d.probability_complement n _).symm
    _ ≤ _ := by
      exact IsOrderedAddMonoid.add_le_add_right _ _ hfail _

end Engine.Independent.Law
