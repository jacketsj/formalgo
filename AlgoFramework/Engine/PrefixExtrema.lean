import Engine.Visits
import Engine.History

/-! Running extrema record bounds on every sample in the processed prefix.
Visit counts identify which coordinates occur in such a prefix. -/

namespace Engine.History

variable {α : Type*} [LinearOrder α] {v sample : Nat → α}

/-- A running minimum is antitone in time. -/
theorem min_antitone (step : ∀ t, v (t + 1) = min (v t) (sample t)) : Antitone v :=
  antitone_nat_of_succ_le fun t => by rw [step]; exact min_le_left _ _

/-- The running minimum is a lower bound for every earlier sample. -/
theorem min_le_sample (step : ∀ t, v (t + 1) = min (v t) (sample t))
    {i j : Nat} (h : i < j) : v j ≤ sample i := by
  calc
    v j ≤ v (i + 1) := min_antitone step (Nat.succ_le_of_lt h)
    _ ≤ sample i := by rw [step]; exact min_le_right _ _

/-- Once at least one sample has been processed, the running minimum is
attained among processed samples if the base is at least the first sample. -/
theorem min_attained (step : ∀ t, v (t + 1) = min (v t) (sample t))
    {T : Nat} (ht : 0 < T) (base : sample 0 ≤ v 0) : ∃ i < T, v T = sample i := by
  induction T with
  | zero => omega
  | succ T ih =>
    by_cases hz : T = 0
    · subst T
      exact ⟨0, by omega, by rw [step, min_eq_right base]⟩
    · obtain ⟨i, hi, he⟩ := ih (Nat.pos_of_ne_zero hz)
      rw [step]
      rcases min_choice (v T) (sample T) with h | h
      · exact ⟨i, by omega, h.trans he⟩
      · exact ⟨T, by omega, h⟩

/-- A running maximum is monotone in time. -/
theorem max_monotone (step : ∀ t, v (t + 1) = max (v t) (sample t)) : Monotone v :=
  min_antitone (α := αᵒᵈ) step

/-- The running maximum is an upper bound for every earlier sample. -/
theorem sample_le_max (step : ∀ t, v (t + 1) = max (v t) (sample t))
    {i j : Nat} (h : i < j) : sample i ≤ v j :=
  min_le_sample (α := αᵒᵈ) step h

/-- If the base is at most the first sample, any nonempty prefix maximum
is attained among the samples of that prefix. -/
theorem max_attained (step : ∀ t, v (t + 1) = max (v t) (sample t))
    {T : Nat} (ht : 0 < T) (base : v 0 ≤ sample 0) : ∃ i < T, v T = sample i :=
  min_attained (α := αᵒᵈ) step ht base

end Engine.History

namespace Engine.Visits

variable {ι : Type*} [DecidableEq ι]

/-- An index has positive count exactly when it occurs before the horizon. -/
theorem positive_iff (x : Nat → ι) (T : Nat) (i : ι) :
    0 < count x T i ↔ ∃ j < T, x j = i := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [count_succ]
    by_cases h : x T = i
    · rw [if_pos h]
      exact iff_of_true (Nat.succ_pos _) ⟨T, Nat.lt_succ_self _, h⟩
    · simp only [h, if_false, Nat.add_zero, ih]
      constructor
      · rintro ⟨j, hj, he⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · rintro ⟨j, hj, he⟩
        have hj' : j < T := by
          by_cases eq : j = T
          · exact False.elim (h (eq ▸ he))
          · omega
        exact ⟨j, hj', he⟩

end Engine.Visits
