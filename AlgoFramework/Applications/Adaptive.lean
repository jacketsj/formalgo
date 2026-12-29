import Engine.Counting

namespace Adaptive
open Engine Engine.Stochastic Engine.Independent

variable {I Ω : Type} [Fintype I] [Fintype Ω]
variable (step : Finset I → Ω → Finset I) (event : Finset I → I → Ω → Prop)
variable [∀ s i, DecidablePred (event s i)] (law : Law Ω) (q : ℚ)

def process : Process Ω (Finset I) where
  stop s := decide (s.card = 0)
  step := step

theorem decay (factor : 0 ≤ q ∧ q < 1)
    (survives : ∀ s w i, i ∈ step s w → i ∈ s ∧ event s i w)
    (mass : ∀ s i, (∑ w, if event s i w then law.mass w else 0) ≤ q) :
    Decay (process step) law q (fun s => (s.card : ℚ)) := by
  apply Decay.by_events id event factor
  · intro s hs
    simp only [process, decide_eq_false_iff_not] at hs
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero hs)
  · exact survives
  · exact mass

theorem random (factor : 0 ≤ q ∧ q < 1)
    (survives : ∀ s w i, i ∈ step s w → i ∈ s ∧ event s i w)
    (mass : ∀ s i, (∑ w, if event s i w then law.mass w else 0) ≤ q)
    (n : ℕ) (s : Finset I) :
    (process step).failureProbability law n s ≤ (s.card : ℚ) * q ^ n :=
  (decay step event law q factor survives mass).random n s

theorem greedy (factor : 0 ≤ q ∧ q < 1)
    (survives : ∀ s w i, i ∈ step s w → i ∈ s ∧ event s i w)
    (mass : ∀ s i, (∑ w, if event s i w then law.mass w else 0) ≤ q)
    (actions : List Ω) (cover : ∀ w, w ∈ actions) (n : ℕ) (s : Finset I)
    (enough : (s.card : ℚ) * q ^ n < 1) :
    (process step).stop (GreedyPolicy.run (process step) id (fun s => (s.card : ℚ)) actions n s) = true :=
  (decay step event law q factor survives mass).greedy cover enough

end Adaptive
