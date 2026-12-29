import Engine.FixedGridRetryGrowth
import BlockFlow.Impl.Finite.OwnedRetry

/-!
# Observable answers and execution cost of the owned solver

The observable answer is a function of the actual natural output
flag and buffer. This interface can be used by any outer consumer
whose postcondition follows from the verified residual.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow.Gen BlockFlow.Rbcd Engine Engine.Independent
open Engine.FixedGrid Engine.FixedGrid.Storage

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

noncomputable def ownedAnswer (r : ℕ) (xs : List (Fin 2)) :=
  readFlag (Retry.flagResult (c.retryInput r xs))

theorem ownedAnswer_eq (r : ℕ) (xs : List (Fin 2)) : c.ownedAnswer r xs = c.solve r xs := by
  rw [ownedAnswer, Retry.flag_eq, readFlag_eq]
  rfl

/-- The exact charge of the owned program and the law on its
observable output, stated with an arbitrary postcondition. -/
structure Answers (r : ℕ) (post : Storage.Dynamic → Prop) (budget : ℝ) : Prop where
  charge : ∀ xs : List (Fin 2),
    (Retry.controllerWork (c.retryInput r xs) : ℝ) ≤ budget
  safe : ∀ xs : List (Fin 2), xs.length = r * c.bitCount →
    ∀ z, c.ownedAnswer r xs = some z → post z
  failure : (Law.uniform (Fin 2)).probability (r * c.bitCount)
    (fun xs => c.ownedAnswer r xs = none) ≤ (1 / 4 : ℚ) ^ r

-- Sketch: Transfer the law by exact equality on each tape. The
-- callback never needs access to the mathematical solution witnesses.
theorem answers {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {ε ζ : ℝ}
    (h : c.Funded rs vs ε ζ) (r : ℕ) {P : Storage.Dynamic → Prop}
    (ok : ∀ z, c.valid z → P z) {B : ℝ} (hb : (c.allowance r : ℝ) ≤ B) :
    c.Answers r P (4 * B) := by
  constructor
  · intro xs
    have hcost : (Retry.controllerWork (c.retryInput r xs) : ℝ) ≤ 4 * c.allowance r := by
      exact_mod_cast c.owned_cost h.toSized r xs
    exact hcost.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  · intro xs hlen z hz
    rw [ownedAnswer_eq] at hz
    exact ok z (c.solve_sound h.toSized r xs hlen hz)
  · simp only [ownedAnswer_eq]
    exact c.solve_failure h r

end BlockFlow.Impl.Finite.AttemptSpec
