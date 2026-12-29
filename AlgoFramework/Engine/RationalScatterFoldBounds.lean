import Engine.RationalScatterFold
import Engine.WordMetric

/-! All-path bounds for the sparse mutable table scan. A fixed
width replacement preserves the row count and every new field
fits the public cap. Untouched fields retain the input bound. -/

namespace Engine.RationalWords.ScatterFold

variable {P : Type}

theorem output_length (size : P → Nat) (term : P → Nat → Update) (x : Input P) :
    (output size term x).2.2.length = x.2.2.length := by
  unfold output
  dsimp only
  generalize List.range (size x.1.2) = is
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons]
    exact (ih (x.1,step term x.1 x.2 i)).trans (step_length term x.1 x.2 i)

-- Sketch: A newly generated row satisfies the guard's cap. Any
-- other row already satisfied the input predicate.
theorem step_fields (term : P → Nat → Update) (p : Env P) (s : Acc) (i B : Nat)
    (hc : Guard.cap p.1 ≤ B) (h : ∀ a ∈ s.2, WordMetric.Fits B a) :
    ∀ a ∈ (step term p s i).2, WordMetric.Fits B a := by
  intro a ha
  change a ∈ s.2.set (term p.2 i).1 (Guard.run (request term ((p,s),i))).2.1 at ha
  rcases List.mem_or_eq_of_mem_set ha with ha | rfl
  · exact h a ha
  · have hw := Guard.run_within (request term ((p,s),i))
    have hn : FixedGrid.magnitude (Guard.run (request term ((p,s),i))).2.1.1 ≤ B :=
      hw.1.trans hc
    have hd : (Guard.run (request term ((p,s),i))).2.1.2 ≤ B := hw.2.trans hc
    obtain ⟨h₁,h₂⟩ := FixedGrid.part_le_magnitude (Guard.run (request term ((p,s),i))).2.1.1
    exact WordMetric.prod (WordMetric.prod (WordMetric.nat (h₁.trans hn))
      (WordMetric.nat (h₂.trans hn))) (WordMetric.nat hd)

theorem output_fields (size : P → Nat) (term : P → Nat → Update) (x : Input P) (B : Nat)
    (hc : Guard.cap x.1.1 ≤ B) (h : ∀ a ∈ x.2.2, WordMetric.Fits B a) :
    ∀ a ∈ (output size term x).2.2, WordMetric.Fits B a := by
  unfold output
  dsimp only
  generalize List.range (size x.1.2) = is
  induction is generalizing x with
  | nil => exact h
  | cons i is ih =>
    rw [List.foldl_cons]
    exact ih (x.1,step term x.1 x.2 i) hc (step_fields term x.1 x.2 i B hc h)

end Engine.RationalWords.ScatterFold
