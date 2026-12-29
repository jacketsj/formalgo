import Engine.UniformTable

/-!
# Uniform dyadic words and paired samples from independent bits

Every fresh bit is supplied by the same abstract method. The
implementation performs no rejection sampling, and uses exactly
the specified number of places even on adversarial bits.
-/

namespace Engine.Coin

variable {Q : Type} {R : Q → Type} (bit : Method R (Fin 2))

/-- Append a binary digit using the product numbering. -/
def word : (b : ℕ) → Method R (Fin (2 ^ b))
  | 0 => pure 0
  | b + 1 => pair (word b) bit finProdFinEquiv

/-- A table of independent dyadic pairs. -/
def pairs (b n : ℕ) : Method R (Fin n → Fin (2 ^ b) × Fin (2 ^ b)) :=
  table (pair (word bit b) (word bit b) (Equiv.refl _)) n

-- Sketch: Each further binary place appends one question.
theorem word_within {price : Q → ℕ} (h : bit.Within price 1) (b : ℕ) :
    (word bit b).Within price b := by
  induction b with
  | zero => exact Method.within_pure _ _
  | succ b ih =>
    rw [word]
    exact pair_within ih h _

-- Sketch: Two words per entry, charged at their full bit lengths.
theorem pairs_within {price : Q → ℕ} (h : bit.Within price 1) (b n : ℕ) :
    (pairs bit b n).Within price (n * (b + b)) :=
  table_within _ (pair_within (word_within bit h b) (word_within bit h b) _) _

variable (provide : ∀ q, PMF (R q))
    (h : bit.interpret provide = PMF.uniformOfFintype (Fin 2))

-- Sketch: There is only one empty word. Every longer word has a
-- unique predecessor and last digit.
include h in
theorem word_uniform (b : ℕ) :
    (word bit b).interpret provide = PMF.uniformOfFintype (Fin (2 ^ b)) := by
  induction b with
  | zero => exact pure_uniform (0 : Fin 1)
  | succ b ih =>
    rw [word]
    exact pair_uniform provide ih h _

-- Sketch: Uniformity on the entire table follows from independent
-- uniforms on both components of each entry.
include h in
theorem pairs_uniform (b n : ℕ) :
    (pairs bit b n).interpret provide =
      PMF.uniformOfFintype (Fin n → Fin (2 ^ b) × Fin (2 ^ b)) := by
  have hw := word_uniform bit provide h b
  exact table_uniform _ provide (pair_uniform provide hw hw _) n

end Engine.Coin
