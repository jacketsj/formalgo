import Engine.HistoryRead

/-! Bundle the local recurrence of a running observation, so its temporal
laws can be used directly on series of values. -/

namespace Engine.History

open scoped BigOperators

/-- A running value combines its preceding value with each new sample. -/
structure Running {A B : Type*} (combine : A → B → A) (v : Nat → A) (sample : Nat → B) : Prop where
  next : ∀ t, v (t + 1) = combine (v t) (sample t)

namespace Running

variable {A B S C D : Type*} {combine : A → B → A} {v : Nat → A} {sample : Nat → B}

/-- A local update law produces a running observation along a history. -/
theorem observe (next : S → S) (init : S) (combine : A → B → A)
    (v : S → A) (sample : S → B) (law : ∀ s, v (next s) = combine (v s) (sample s)) :
    Running combine (watch next init v) (watch next init sample) :=
  ⟨watch_eq next init v (fun s => combine (v s) (sample s)) law⟩

/-- Maintain an invariant of the running value using its local recurrence. -/
theorem invariant (h : Running combine v sample) {P : Nat → A → Prop}
    (initial : P 0 (v 0))
    (step : ∀ t, P t (v t) → P (t + 1) (combine (v t) (sample t))) :
    ∀ t, P t (v t) := by
  intro t
  induction t with
  | zero => exact initial
  | succ t ih => rw [h.next]; exact step t ih

/-- Project a running value and its samples through a commuting operation. -/
theorem map (h : Running combine v sample) (value : A → C) (observe : B → D)
    (combine' : C → D → C)
    (commute : ∀ a b, value (combine a b) = combine' (value a) (observe b)) :
    Running combine' (fun t => value (v t)) (fun t => observe (sample t)) :=
  ⟨fun t => by rw [h.next, commute]⟩

section Extrema

variable {α : Type*} [LinearOrder α] {v sample : Nat → α}

theorem antitone (h : Running min v sample) : Antitone v := min_antitone h.next

theorem le_sample (h : Running min v sample) {i j : Nat} (hi : i < j) : v j ≤ sample i :=
  min_le_sample h.next hi

theorem min_attained (h : Running min v sample) {T : Nat} (ht : 0 < T)
    (base : sample 0 ≤ v 0) : ∃ i < T, v T = sample i :=
  History.min_attained h.next ht base

theorem monotone (h : Running max v sample) : Monotone v := max_monotone h.next

theorem sample_le (h : Running max v sample) {i j : Nat} (hi : i < j) : sample i ≤ v j :=
  sample_le_max h.next hi

theorem max_attained (h : Running max v sample) {T : Nat} (ht : 0 < T)
    (base : v 0 ≤ sample 0) : ∃ i < T, v T = sample i :=
  History.max_attained h.next ht base

end Extrema

/-- A running sum adds exactly the samples before its current time. -/
theorem sum_eq {R : Type*} [AddCommMonoid R] {v inc : Nat → R}
    (h : Running (· + ·) v inc) (T : Nat) : v T = v 0 + ∑ t ∈ Finset.range T, inc t :=
  History.sum_eq (fun t _ => h.next t)

end Running
end Engine.History
