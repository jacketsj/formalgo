import Engine.History
import Mathlib.Data.Nat.Find

/-! Search an indexed range from a saved lower bound. When a changing
predicate can only lose solutions, the returned position can be reused. -/
namespace Engine

private theorem seekExists (test : Nat → Prop) (stop start : Nat) :
    ∃ i, start ≤ i ∧ (stop ≤ i ∨ test i) :=
  ⟨max start stop, le_max_left _ _, Or.inl (le_max_right _ _)⟩

/-- First accepted position from start, or stop when none remains.
A start beyond the range stays beyond the range. -/
def seek (stop start : Nat) (test : Nat → Prop) [DecidablePred test] : Nat :=
  min (max stop start) (Nat.find (seekExists test stop start))

namespace seek
variable {stop start : Nat} {test : Nat → Prop} [DecidablePred test]

private theorem eq_find (stop start : Nat) (test : Nat → Prop) [DecidablePred test] :
    seek stop start test = Nat.find (seekExists test stop start) :=
  Nat.min_eq_right (Nat.find_min' (seekExists test stop start)
    ⟨le_max_right _ _, Or.inl (le_max_left _ _)⟩)

theorem start_le (stop start : Nat) (test : Nat → Prop) [DecidablePred test] :
    start ≤ seek stop start test := by
  rw [eq_find]
  exact (Nat.find_spec (seekExists test stop start)).1

theorem found (h : seek stop start test < stop) : test (seek stop start test) := by
  rw [eq_find] at *
  exact (Nat.find_spec (seekExists test stop start)).2.resolve_left (Nat.not_le.mpr h)

theorem le_of_hit {i : Nat} (lo : start ≤ i) (h : test i) :
    seek stop start test ≤ i := by
  rw [eq_find]
  exact Nat.find_min' (seekExists test stop start) ⟨lo, Or.inr h⟩

theorem le_stop (h : start ≤ stop) (test : Nat → Prop) [DecidablePred test] :
    seek stop start test ≤ stop := by
  rw [eq_find]
  exact Nat.find_min' (seekExists test stop start) ⟨h, Or.inl le_rfl⟩

theorem eq_of_end (h : stop ≤ start) (test : Nat → Prop) [DecidablePred test] :
    seek stop start test = start := by
  apply Nat.le_antisymm _ (start_le _ _ _)
  rw [eq_find]
  exact Nat.find_min' (seekExists test stop start) ⟨le_rfl, Or.inl h⟩

theorem missed {i : Nat} (lo : start ≤ i) (lt : i < seek stop start test) : ¬test i := by
  exact fun hi => Nat.not_le.mpr lt (le_of_hit lo hi)

theorem absent (h : start ≤ stop) :
    seek stop start test = stop ↔ ∀ i, start ≤ i → i < stop → ¬test i := by
  refine ⟨fun he i lo hi => missed lo (he.symm ▸ hi), fun none => ?_⟩
  have le := le_stop h test
  by_contra ne
  have lt := lt_of_le_of_ne le ne
  have no := none _ (start_le stop start test) lt
  exact no (found lt)

/-- When possibilities only disappear, the previous position can be
used as the new lower bound. -/
theorem reuse {next : Nat → Prop} [DecidablePred next] (h : start ≤ stop)
    (shrinks : ∀ i, start ≤ i → i < stop → next i → test i) :
    seek stop (seek stop start test) next = seek stop start next := by
  have ha := le_stop h test
  have hb := le_stop h next
  have hab : seek stop start test ≤ seek stop start next := by
    rcases eq_or_lt_of_le hb with he | lt
    · rw [he]
      exact ha
    exact le_of_hit (start_le _ _ _) (shrinks _ (start_le _ _ _) lt (found lt))
  apply Nat.le_antisymm
  · rcases eq_or_lt_of_le hb with he | lt
    · rw [he]
      exact le_stop ha next
    exact le_of_hit hab (found lt)
  · have hc := le_stop ha next
    rcases eq_or_lt_of_le hc with he | lt
    · rw [he]
      exact hb
    exact le_of_hit ((start_le _ _ _).trans (start_le _ _ _)) (found lt)

/-- On a decreasing sequence of keys the first accepted position
attains the largest remaining key. -/
theorem optimal {α : Type*} [Preorder α] (key : Nat → α)
    (sorted : AntitoneOn key (Set.Ico start stop))
    {j : Nat} (lo : start ≤ j) (hi : j < stop) (ok : test j) :
    test (seek stop start test) ∧ key j ≤ key (seek stop start test) := by
  have le : seek stop start test ≤ j := le_of_hit lo ok
  have lt := le.trans_lt hi
  exact ⟨found lt, sorted ⟨start_le _ _ _, lt⟩ ⟨lo,hi⟩ le⟩

/-- The cost beyond one probe is exactly a decrease in the number
of positions still available. No monotonicity assumption is needed. -/
theorem balance (stop start : Nat) (test : Nat → Prop) [DecidablePred test] :
    (seek stop start test - start) + (stop - seek stop start test) = stop - start := by
  rcases le_total start stop with h | h
  · have := start_le stop start test
    have := le_stop h test
    omega
  · rw [eq_of_end h]
    simp

/-- A history which moves forward without resetting pays for each
passed position once. Tests may depend on earlier results. -/
theorem total_advance (stop : Nat) (pos : Nat → Nat) (tests : Nat → Nat → Prop)
    [∀ t, DecidablePred (tests t)] {T : Nat}
    (step : ∀ t < T, pos (t + 1) = seek stop (pos t) (tests t)) :
    (∑ t ∈ Finset.range T, (pos (t + 1) - pos t)) + (stop - pos T) = stop - pos 0 := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_assoc, step t (Nat.lt_succ_self t), balance]
    exact ih (fun i hi => step i (Nat.lt_succ_of_lt hi))

/-- A jump backwards can be charged to an explicit refill. Repeated
search, insertion, and reset therefore share the same telescoping law. -/
theorem total_with_refills {T : Nat} (remaining used added : Nat → Nat)
    (step : ∀ t < T, used t + remaining (t + 1) ≤ remaining t + added t) :
    (∑ t ∈ Finset.range T, used t) + remaining T ≤
      remaining 0 + ∑ t ∈ Finset.range T, added t := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have before := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have now := step t (Nat.lt_succ_self t)
    omega

end seek
end Engine
