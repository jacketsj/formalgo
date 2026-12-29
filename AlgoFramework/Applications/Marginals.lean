import Engine.Counting

namespace Marginals
open Engine Engine.Stochastic Engine.Independent

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

variable (miss : Ω → Finset I)

def process : Process Ω (Finset I) where
  stop s := decide (s.card = 0)
  step s w := s ∩ miss w

variable (law : Law Ω) (q : ℚ)
variable (factor : 0 ≤ q ∧ q < 1)
variable (marginal : ∀ i, (∑ w, if i ∈ miss w then law.mass w else 0) ≤ q)

include factor marginal in
theorem decay : Decay (process miss) law q (fun s => (s.card : ℚ)) := by
  apply Decay.of_card id factor
  · intro s hs
    simp only [process, decide_eq_false_iff_not] at hs
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero hs)
  · intro s w _ i hi
    exact (Finset.mem_inter.mp hi).1
  · intro s i hi _
    simpa only [process, id_eq, Finset.mem_inter, show i ∈ s from hi, true_and] using marginal i

include factor marginal in
theorem random (n : ℕ) (s : Finset I) :
    (process miss).failureProbability law n s ≤ (s.card : ℚ) * q ^ n :=
  (decay miss law q factor marginal).random n s

include law factor marginal in
theorem deterministic (actions : List Ω) (cover : ∀ w, w ∈ actions)
    (n : ℕ) (s : Finset I) (enough : (s.card : ℚ) * q ^ n < 1) :
    (process miss).stop (GreedyPolicy.run (process miss) id
      (fun s => (s.card : ℚ)) actions n s) = true :=
  (decay miss law q factor marginal).greedy cover enough

end Marginals
