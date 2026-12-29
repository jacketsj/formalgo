import Engine.Decay

namespace Engine.Stochastic.Decay
open Independent

variable {Ω S I : Type} [Fintype Ω] [Fintype I] {p : Process Ω S} {law : Law Ω} {q : ℚ}

/-- Linearity of expectation for a random finite set. Membership events
may be correlated arbitrarily. -/
theorem expected_card [DecidableEq I] (law : Law Ω) (set : Ω → Finset I) :
    (∑ w, law.mass w * ((set w).card : ℚ)) =
      ∑ i, ∑ w, if i ∈ set w then law.mass w else 0 := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-- Per-element survival bounds imply contraction of the cardinality.
No independence between elements and no choice of representation are required. -/
theorem of_card (active : S → Finset I) (factor : 0 ≤ q ∧ q < 1)
    (nonempty : ∀ s, p.stop s = false → (active s).Nonempty)
    (subset : ∀ s w, p.stop s = false → active (p.step s w) ⊆ active s)
    [DecidableEq I]
    (survival : ∀ s i, i ∈ active s → p.stop s = false →
      (∑ w, if i ∈ active (p.step s w) then law.mass w else 0) ≤ q) :
    Decay p law q (fun s => ((active s).card : ℚ)) where
  factor := factor
  nonneg _ := Nat.cast_nonneg _
  floor s hs := by exact_mod_cast Finset.card_pos.mpr (nonempty s hs)
  contracts s hs := by
    rw [expected_card]
    calc
      _ ≤ ∑ i, if i ∈ active s then q else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ active s
        · simpa [hi] using survival s i hi hs
        · have absent (w) : i ∉ active (p.step s w) := fun h => hi (subset s w hs h)
          simp [hi,absent]
      _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

end Engine.Stochastic.Decay

namespace Engine.Stochastic.Decay
open Independent
variable {Ω S I : Type} [Fintype Ω] [Fintype I] {p : Process Ω S} {law : Law Ω} {q : ℚ}

/-- Charge every surviving element to an event of bounded mass. The event
may depend on the current state and may overestimate actual survival. -/
theorem by_events (active : S → Finset I) (event : S → I → Ω → Prop)
    [∀ s i, DecidablePred (event s i)] (factor : 0 ≤ q ∧ q < 1)
    (failure : ∀ s, p.stop s = false → (active s).Nonempty)
    (survives : ∀ s w i, i ∈ active (p.step s w) → i ∈ active s ∧ event s i w)
    (mass : ∀ s i, (∑ w, if event s i w then law.mass w else 0) ≤ q) :
    Decay p law q (fun s => ((active s).card : ℚ)) := by
  classical
  refine of_card active factor failure (fun s w _ i hi => (survives s w i hi).1) ?_
  intro s i _ _
  refine le_trans (Finset.sum_le_sum ?_) (mass s i)
  intro w _
  by_cases h : i ∈ active (p.step s w)
  · simp [h,(survives s w i h).2]
  · simp only [if_neg h]
    split
    · exact law.nonneg _
    · exact le_rfl

end Engine.Stochastic.Decay
