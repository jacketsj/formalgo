import Engine.Counting

open Engine Engine.Stochastic Engine.Independent
open scoped BigOperators

namespace Obligations

variable {I Ω : Type} [Fintype I] [Fintype Ω]

/-- A draw removes exactly the outstanding obligations that it hits. -/
def process (hit : Ω → I → Bool) : Process Ω (Finset I) where
  stop s := decide (s.card = 0)
  step s w := s.filter fun i => hit w i = false

/-- The total mass of draws that leave one obligation unresolved. -/
def missMass (law : Law Ω) (hit : Ω → I → Bool) (i : I) : ℚ :=
  ∑ w, if hit w i then 0 else law.mass w

/-- The same local contraction certificate serves independent sampling and greedy execution. -/
theorem decay (hit : Ω → I → Bool) (law : Law Ω) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ i, missMass law hit i ≤ q) :
    Decay (process hit) law q (fun s => (s.card : ℚ)) := by
  apply Decay.by_events id (fun _ i w => hit w i ≠ true) factor
  · intro s hs
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero (of_decide_eq_false hs))
  · intro s w i hi
    simpa [process] using hi
  · intro _ i
    simpa only [missMass,ne_eq,ite_not] using miss i

theorem failureProbability_le (hit : Ω → I → Bool) (law : Law Ω) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ i, missMass law hit i ≤ q)
    (n : ℕ) (s : Finset I) :
    (process hit).failureProbability law n s ≤ (s.card : ℚ) * q ^ n :=
  (decay hit law factor miss).random n s

theorem greedy_success (hit : Ω → I → Bool) (law : Law Ω) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ i, missMass law hit i ≤ q)
    {actions : List Ω} (cover : ∀ w, w ∈ actions) {n : ℕ} {s : Finset I}
    (enough : (s.card : ℚ) * q ^ n < 1) :
    (process hit).stop
      (GreedyPolicy.run (process hit) id (fun t => (t.card : ℚ)) actions n s) = true :=
  (decay hit law factor miss).greedy cover enough

end Obligations
