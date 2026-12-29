import Mathlib.Data.List.Induction
import Mathlib.Order.OrderDual

/-! Extrema over the eligible elements of a list. -/

namespace Engine.Extremum

variable {α β : Type*} [LinearOrder β]

private def step (allow : α → Prop) [DecidablePred allow] (score : α → β)
    (r : Nat × β) (a : α) : Nat × β :=
  if allow a ∧ (r.1 = 0 ∨ score a ≤ r.2) then (1, score a) else r

private def scan (xs : List α) (allow : α → Prop) [DecidablePred allow]
    (score : α → β) (fallback : β) : Nat × β :=
  xs.foldl (step allow score) ((0 : Nat), fallback)

/-- The least eligible score, or the fallback if no element is eligible. -/
def minimumD (xs : List α) (allow : α → Prop) [DecidablePred allow]
    (score : α → β) (fallback : β) : β :=
  (scan xs allow score fallback).2

variable (allow : α → Prop) [DecidablePred allow] (score : α → β) (fallback : β)

private theorem scan_spec (xs : List α) :
    (scan xs allow score fallback = (0, fallback) ∨
      ∃ a ∈ xs, allow a ∧ scan xs allow score fallback = (1, score a)) ∧
    (∀ a ∈ xs, allow a →
      (scan xs allow score fallback).1 = 1 ∧ (scan xs allow score fallback).2 ≤ score a) := by
  induction xs using List.reverseRecOn with
  | nil => simp [scan]
  | append_singleton xs a ih =>
    let r := scan xs allow score fallback
    have hr : scan (xs ++ [a]) allow score fallback = step allow score r a := by
      simp [scan, r, List.foldl_append]
    rw [hr]
    change (r = (0, fallback) ∨ ∃ b ∈ xs, allow b ∧ r = (1, score b)) ∧
      (∀ b ∈ xs, allow b → r.1 = 1 ∧ r.2 ≤ score b) at ih
    rcases ih with ⟨hstate, hlower⟩
    by_cases h : allow a ∧ (r.1 = 0 ∨ score a ≤ r.2)
    · rw [step, if_pos h]
      refine ⟨Or.inr ⟨a, by simp, h.1, rfl⟩, ?_⟩
      intro b hb ok
      refine ⟨rfl, ?_⟩
      rcases List.mem_append.mp hb with hb | hb
      · have hb' := hlower b hb ok
        rcases h.2 with hz | hle
        · rw [hb'.1] at hz
          cases hz
        · exact le_trans hle hb'.2
      · rw [List.mem_singleton.mp hb]
    · rw [step, if_neg h]
      refine ⟨?_, ?_⟩
      · rcases hstate with hi | ⟨b, hb, ok, heq⟩
        · exact Or.inl hi
        · exact Or.inr ⟨b, List.mem_append_left _ hb, ok, heq⟩
      · intro b hb ok
        rcases List.mem_append.mp hb with hb | hb
        · exact hlower b hb ok
        · have heq := List.mem_singleton.mp hb
          subst b
          have hn : r.1 ≠ 0 := fun hz => h ⟨ok, Or.inl hz⟩
          refine ⟨?_, le_of_not_ge fun hle => h ⟨ok, Or.inr hle⟩⟩
          rcases hstate with hi | ⟨b, hb, hok, heq⟩
          · exact False.elim (hn (by rw [hi]))
          · rw [heq]

variable {xs : List α} {a : α} {z : β}

theorem minimumD_le (mem : a ∈ xs) (ok : allow a) :
    minimumD xs allow score fallback ≤ score a :=
  ((scan_spec allow score fallback xs).2 a mem ok).2

theorem minimumD_attained (hex : ∃ a ∈ xs, allow a) :
    ∃ a ∈ xs, allow a ∧ minimumD xs allow score fallback = score a := by
  obtain ⟨b, hb, ok⟩ := hex
  obtain ⟨hstate, hlower⟩ := scan_spec allow score fallback xs
  rcases hstate with hi | ⟨a, ha, ha', heq⟩
  · have h := (hlower b hb ok).1
    rw [hi] at h
    cases h
  · exact ⟨a, ha, ha', congrArg Prod.snd heq⟩

theorem minimumD_empty (empty : ∀ a ∈ xs, ¬ allow a) :
    minimumD xs allow score fallback = fallback := by
  rcases (scan_spec allow score fallback xs).1 with hi | ⟨a, ha, ok, _⟩
  · exact congrArg Prod.snd hi
  · exact False.elim (empty a ha ok)

theorem le_minimumD_iff (hex : ∃ a ∈ xs, allow a) :
    z ≤ minimumD xs allow score fallback ↔ ∀ a ∈ xs, allow a → z ≤ score a := by
  constructor
  · intro h a ha ok
    exact le_trans h (minimumD_le allow score fallback ha ok)
  · intro h
    obtain ⟨a, ha, ok, heq⟩ := minimumD_attained allow score fallback hex
    rw [heq]
    exact h a ha ok

/-- The greatest eligible score, or the fallback if no element is eligible. -/
def maximumD (xs : List α) (allow : α → Prop) [DecidablePred allow]
    (score : α → β) (fallback : β) : β :=
  minimumD (β := βᵒᵈ) xs allow score fallback

theorem le_maximumD (mem : a ∈ xs) (ok : allow a) :
    score a ≤ maximumD xs allow score fallback :=
  minimumD_le (β := βᵒᵈ) allow score fallback mem ok

theorem maximumD_attained (hex : ∃ a ∈ xs, allow a) :
    ∃ a ∈ xs, allow a ∧ maximumD xs allow score fallback = score a :=
  minimumD_attained (β := βᵒᵈ) allow score fallback hex

theorem maximumD_empty (empty : ∀ a ∈ xs, ¬ allow a) :
    maximumD xs allow score fallback = fallback :=
  minimumD_empty (β := βᵒᵈ) allow score fallback empty

theorem maximumD_le_iff (hex : ∃ a ∈ xs, allow a) :
    maximumD xs allow score fallback ≤ z ↔ ∀ a ∈ xs, allow a → score a ≤ z :=
  le_minimumD_iff (β := βᵒᵈ) allow score fallback hex

end Engine.Extremum
