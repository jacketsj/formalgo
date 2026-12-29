import Engine.FixedGridRetry
import BlockFlow.Gen.SlicedRetry
import BlockFlow.Impl.Finite.BitAttempt

/-!
# A bounded retry solver on a single fair-bit tape

The output is the first accepted buffer if one exists. Its correctness
uses only sizing hypotheses. The solution witnesses and drift budget
are required for the quantitative guarantee of finding such a buffer.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Algo BlockFlow.Ipm.Driver
open Engine Engine.Independent Engine.FixedGrid Engine.FixedGrid.Storage

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

noncomputable def header : Retry.Header :=
  (primitiveInput c.a c.d c.R c.k c.g c.n (2 ^ b) c.U c.s c.Bmin c.Bmax,
    c.K * 2, b, 2 ^ b, acceptanceControls c.n c.U c.θ c.η c.τ)

noncomputable def retryInput (r : ℕ) (xs : List (Fin 2)) : Retry.Input :=
  (c.header, r, c.bitCount, xs.map Fin.val)

noncomputable def solve (r : ℕ) (xs : List (Fin 2)) :=
  SlicedRetry.observe (Retry.result (c.retryInput r xs))

-- Sketch: The first accepted output has the single-attempt guarantee.
theorem solve_sound (h : c.Sized) (r : ℕ) (xs : List (Fin 2))
    (hlen : xs.length = r * c.bitCount) {t : Storage.Dynamic} (ht : c.solve r xs = some t) :
    Passes S c.η (decoded c.n (coordinates S t)) := by
  refine repeated_sound Retry.call c.header c.bitCount
    (fun z => Passes S c.η (decoded c.n (coordinates S z))) ?_ r xs hlen ht
  intro bits hl y hy
  change SlicedRetry.observe (BitAttempt.result (c.bitInput bits)) = some y at hy
  unfold SlicedRetry.observe at hy
  split at hy
  · rename_i ha
    rw [← Option.some.inj hy]
    exact c.bit_sound h bits hl ha
  · contradiction

-- Sketch: The per-attempt verdict is exactly absence or presence
-- of the observed payload, including for the empty draw tape.
theorem solve_failure {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {ε ζ : ℝ}
    (h : c.Funded rs vs ε ζ) (r : ℕ) :
    (Law.uniform (Fin 2)).probability (r * c.bitCount) (fun xs => c.solve r xs = none) ≤
      (1 / 4 : ℚ) ^ r := by
  change (Law.uniform (Fin 2)).probability (r * c.bitCount)
    (fun xs => repeated Retry.call c.header r c.bitCount xs = none) ≤ _
  rw [repeated_none]
  have he (xs : List (Fin 2)) :
      (SlicedRetry.observe (Retry.call (c.header, xs.map Fin.val)) = none) =
      ((BitAttempt.result (c.bitInput xs)).2 = false) := by
    change (SlicedRetry.observe (BitAttempt.result (c.bitInput xs)) = none) = _
    simp [SlicedRetry.observe]
  simp only [he]
  apply pow_le_pow_left₀ _ (c.bit_failure h)
  exact Law.probability_nonneg _ _ _

end BlockFlow.Impl.Finite.AttemptSpec
