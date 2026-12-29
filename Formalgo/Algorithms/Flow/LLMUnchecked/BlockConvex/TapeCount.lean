import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredBits
import BlockFlow.MaxFlow.Public.Count

set_option linter.all false

/-! # Counting rejecting tapes for the public machine specification

This is the probability part of the release argument. The chosen
algorithm still needs its own implementation, time and encoding proofs.
-/
namespace Formalgo.Algorithms.BlockConvexFlow
open BlockFlow Engine.Independent

/-- Fraction of length-n bit strings causing the specified event. -/
noncomputable def tapeFraction (n : ℕ) (event : List Bool → Prop) : ℚ := by
  classical
  exact (Finset.univ.filter (fun bits : Fin n → Fin 2 =>
    event ((List.ofFn bits).map finTwoEquiv))).card / (2 : ℚ)^n

-- Convert the same Boolean event to the max-flow machine's bit alphabet.
theorem tapeFraction_eq (n : ℕ) (event : List Bool → Prop) :
    ENNReal.ofReal (tapeFraction n event : ℝ) =
      (fairBits n).toOuterMeasure {bits | event bits} := by
  classical
  let p := fun xs : List (Fin 2) => event (xs.map finTwoEquiv)
  have hc : tapeFraction n event = (Law.uniform (Fin 2)).probability n p := by
    rw [BlockFlow.MaxFlow.Public.tape_probability]
    simp [tapeFraction, Law.indicator, p]
  rw [hc, ← Gen.tapePMF_event]
  unfold fairBits
  rw [← Ipm.Nonlinear.Tape.uniform_tape_equiv finTwoEquiv n,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- Apply this to the actual rejection event after establishing the
per-tape simulation. It also works for a conservative exceptional set. -/
theorem tapeFraction_le {n : ℕ} {event : List Bool → Prop} {risk : ℝ} (hr : 0 ≤ risk)
    (h : (fairBits n).toOuterMeasure {bits | event bits} ≤ ENNReal.ofReal risk) :
    (tapeFraction n event : ℝ) ≤ risk := by
  rw [← tapeFraction_eq] at h
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp h

/-- It suffices to simulate the reference rejection event on actual
machine inputs. The program's behavior on other lengths is irrelevant. -/
theorem tapeFraction_mono {n : ℕ} {p q : List Bool → Prop}
    (h : ∀ xs, xs.length = n → p xs → q xs) :
    tapeFraction n p ≤ tapeFraction n q := by
  classical
  unfold tapeFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ (by simp) (Finset.mem_filter.mp hx).2⟩

namespace StoredTape

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (h : Valid I f₀ L ε δ) (a : ℕ)

/-- Uniform counting bound for any installed family of stored trials.
Use `oracle h a` for general costs or `StoredCircuit.sources` for circuits. -/
theorem counted (p : Sources h a) :
    (tapeFraction (bitBudget h a) (fun bits => (run h a p bits).1 = none) : ℝ)
      ≤ 1 / max 2 (I.R f₀ L ε δ) ^ a := by
  apply tapeFraction_le (by positivity)
  exact (transfer h a p).1

/-- The rejection bound transfers to any physical implementation
whose rejection implies failure of this replay on prescribed tapes.
A rounded implementation with a different law can use `tapeFraction_le`
directly after proving its own fair-bit bound. -/
theorem counted_of_replay (p : Sources h a) (reject : List Bool → Prop)
    (sim : ∀ bits, bits.length = bitBudget h a → reject bits → (run h a p bits).1 = none) :
    (tapeFraction (bitBudget h a) reject : ℝ) ≤ 1 / max 2 (I.R f₀ L ε δ) ^ a :=
  (Rat.cast_le.mpr (tapeFraction_mono sim)).trans (counted h a p)

end StoredTape
end Formalgo.Algorithms.BlockConvexFlow
