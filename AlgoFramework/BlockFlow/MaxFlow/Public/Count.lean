import Engine.Chance
import Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlowSpec

/-! # Count the rejecting strings in an independent bit experiment -/
namespace BlockFlow.MaxFlow.Public
open Engine.Independent Formalgo.Algorithms.MaxFlow

-- Sketch: Split the finite function at its first coordinate. The
-- factor one half is exactly the mass of either head bit.
theorem tape_probability (n : ℕ) (p : List (Fin 2) → Prop) :
    (Law.uniform (Fin 2)).probability n p =
      (∑ b : Fin n → Fin 2, Law.indicator (p (List.ofFn b))) / 2^n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Law.probability_succ, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Fin 2),
        Fintype.sum_prod_type, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih,Law.uniform_mass,Fintype.card_fin,Nat.cast_ofNat,pow_succ]
    have head (t : Fin n → Fin 2) :
        List.ofFn ((Fin.consEquiv fun _ : Fin (n+1) => Fin 2) (b,t)) = b :: List.ofFn t := by
      rw [List.ofFn_succ]
      simp
    simp only [head]
    ring

-- Sketch: Convert the indicator sum to the cardinality of the exact
-- exceptional set used by the public input/output specification.
theorem count_bad {r} (bad : Trial r → Prop) (G : Network) (p : List (Fin 2) → Prop)
    (h : ∀ b, bad ⟨G,b⟩ ↔ p (List.ofFn b)) :
    failureProbability bad G = (Law.uniform (Fin 2)).probability (r G) p := by
  classical
  rw [tape_probability,failureProbability]
  simp only [Law.indicator, ← h]
  simp [← Finset.sum_filter]

end BlockFlow.MaxFlow.Public
