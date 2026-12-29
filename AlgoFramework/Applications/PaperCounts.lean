import Engine.Counting

open Engine Engine.Stochastic Engine.Independent
open scoped BigOperators

namespace PaperCounts

variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I]

def process (resolves : Ω → Finset I) : Process Ω (Finset I) where
  stop s := decide (s.card = 0)
  step s w := s.filter (fun i => i ∉ resolves w)

def potential (s : Finset I) : ℚ := s.card

def greedy (resolves : Ω → Finset I) (actions : List Ω) (n : ℕ) (s : Finset I) :
    Finset I :=
  GreedyPolicy.run (process resolves) id potential actions n s

variable {resolves : Ω → Finset I} {law : Law Ω} {q : ℚ}

private theorem certified (factor : 0 ≤ q ∧ q < 1)
    (miss : ∀ i, (∑ w, if i ∉ resolves w then law.mass w else 0) ≤ q) :
    Decay (process resolves) law q potential := by
  apply Decay.of_card id factor
  · intro s hs
    apply Finset.card_pos.mp
    exact Nat.pos_of_ne_zero (by simpa [process] using hs)
  · intro s w _ i hi
    exact (Finset.mem_filter.mp hi).1
  · intro s i hi _
    change i ∈ s at hi
    simpa only [id_eq, process, Finset.mem_filter, hi, true_and] using miss i

theorem failure_le (factor : 0 ≤ q ∧ q < 1)
    (miss : ∀ i, (∑ w, if i ∉ resolves w then law.mass w else 0) ≤ q)
    (n : ℕ) (s : Finset I) :
    (process resolves).failureProbability law n s ≤ (s.card : ℚ) * q ^ n :=
  (certified factor miss).random n s

theorem greedy_succeeds (factor : 0 ≤ q ∧ q < 1)
    (miss : ∀ i, (∑ w, if i ∉ resolves w then law.mass w else 0) ≤ q)
    {actions : List Ω} (cover : ∀ w, w ∈ actions) {n : ℕ} {s : Finset I}
    (enough : (s.card : ℚ) * q ^ n < 1) :
    greedy resolves actions n s = ∅ := by
  have stopped := (certified factor miss).greedy cover enough
  simpa [process, greedy] using stopped

end PaperCounts
