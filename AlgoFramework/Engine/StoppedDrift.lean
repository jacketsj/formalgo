import Engine.Likely
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-! A finite-horizon tail bound for a process with nonnegative potential and
nonpositive expected drift on an invariant. -/

namespace Engine.Stochastic.Process

open Engine.Independent
open scoped BigOperators

variable {Ω S : Type*} [Fintype Ω]

/-- A nonnegative potential whose one-step expectation never increases
bounds the probability of exceeding a positive threshold at any fixed horizon. -/
theorem tail_of_drift (p : Process Ω S) (d : Law Ω) (inv : S → Prop)
    (φ : S → ℝ)
    (stable : ∀ s, inv s → p.stop s = false → ∀ x, inv (p.step s x))
    (pos : ∀ s, inv s → 0 ≤ φ s)
    (drift : ∀ s, inv s → p.stop s = false →
      (∑ x, (d.mass x : ℝ) * φ (p.step s x)) ≤ φ s)
    (B : ℝ) (hB : 0 < B) (n : Nat) (s : S) (hs : inv s) :
    (d.probability n (fun xs => B ≤ φ (p.run xs s)) : ℝ) ≤ φ s / B := by
  have bound (t : S) (ht : inv t) :
      (Law.indicator (B ≤ φ t) : ℝ) ≤ φ t / B := by
    by_cases h : B ≤ φ t
    · rw [Law.indicator_true h, Rat.cast_one]
      exact (le_div_iff₀ hB).2 (by simpa using h)
    · rw [Law.indicator_false h, Rat.cast_zero]
      exact div_nonneg (pos t ht) hB.le
  induction n generalizing s with
  | zero => simpa [run] using bound s hs
  | succ n ih =>
    cases hstop : p.stop s with
    | true =>
      simpa only [p.run_stopped hstop, Law.probability, d.average_const] using bound s hs
    | false =>
      rw [d.probability_succ]
      push_cast
      simp only [run, hstop, Bool.false_eq_true, if_false]
      calc
        _ ≤ ∑ x, (d.mass x : ℝ) * (φ (p.step s x) / B) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
            (ih (p.step s x) (stable s hs hstop x)) (by exact_mod_cast d.nonneg x))
        _ = (∑ x, (d.mass x : ℝ) * φ (p.step s x)) / B := by
          simp only [Finset.sum_div, mul_div_assoc]
        _ ≤ φ s / B := div_le_div_of_nonneg_right (drift s hs hstop) hB.le

/-- An event forcing the threshold to be reached at the horizon has the
same probability bound. The implication need only hold on lists of length `n`. -/
theorem probability_le_of_drift (p : Process Ω S) (d : Law Ω) (inv : S → Prop)
    (φ : S → ℝ)
    (stable : ∀ s, inv s → p.stop s = false → ∀ x, inv (p.step s x))
    (pos : ∀ s, inv s → 0 ≤ φ s)
    (drift : ∀ s, inv s → p.stop s = false →
      (∑ x, (d.mass x : ℝ) * φ (p.step s x)) ≤ φ s)
    (B : ℝ) (hB : 0 < B) (n : Nat) (s : S) (hs : inv s)
    (E : List Ω → Prop)
    (hE : ∀ xs, xs.length = n → E xs → B ≤ φ (p.run xs s)) :
    (d.probability n E : ℝ) ≤ φ s / B := by
  calc
    _ ≤ (d.probability n (fun xs => B ≤ φ (p.run xs s)) : ℝ) := by
      exact_mod_cast d.probability_mono n hE
    _ ≤ _ := p.tail_of_drift d inv φ stable pos drift B hB n s hs

end Engine.Stochastic.Process
