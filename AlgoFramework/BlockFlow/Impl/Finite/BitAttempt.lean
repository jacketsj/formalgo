import BlockFlow.Gen.BitWords
import BlockFlow.Impl.Finite.AttemptFailure
import Engine.FixedGridBitAttempt

/-!
# A single finite attempt on an explicit fair-bit tape

The draw alphabet is dyadic. Allocate exactly two fixed-width words
per transition. The probability transfer is exact and preserves the
one-quarter rejection bound.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Algo BlockFlow.Ipm.Driver
open Engine Engine.Independent Engine.FixedGrid Engine.FixedGrid.Storage

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

abbrev bitCount := c.K * 2 * b

noncomputable def bitInput (bits : List (Fin 2)) : BitAttempt.Input :=
  ((primitiveInput c.a c.d c.R c.k c.g c.n (2 ^ b) c.U c.s c.Bmin c.Bmax,
    c.K * 2, b, 2 ^ b, bits.map Fin.val),
    acceptanceControls c.n c.U c.θ c.η c.τ)

theorem expand_bits (f : Fin c.bitCount → Fin 2) :
    BitAttempt.expand (c.bitInput (List.ofFn f)) =
      c.input (List.ofFn (BitWords.draws c.K b f)) := by
  have h := bitWords_ofFn c.K b f
  unfold bitWords at h
  exact congrArg (fun w => ((primitiveInput c.a c.d c.R c.k c.g c.n (2 ^ b)
    c.U c.s c.Bmin c.Bmax, w), acceptanceControls c.n c.U c.θ c.η c.τ)) h

-- Sketch: Every bit tape of the declared length corresponds to
-- one legal paired tape, including for the single-element alphabet.
theorem bit_sound (h : c.Sized) (bits : List (Fin 2)) (hlen : bits.length = c.bitCount) :
    let y := BitAttempt.result (c.bitInput bits)
    y.2 = true → Passes S c.η (decoded c.n (coordinates S y.1)) := by
  let f : Fin c.bitCount → Fin 2 := fun i => bits[i.val]'(by rw [hlen]; exact i.isLt)
  have he : bits = List.ofFn f := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi _
      simp [f]
  rw [he, BitAttempt.result, c.expand_bits f]
  exact c.sound h _

-- Sketch: Reindex the event by the exact fixed-width bijection.
theorem bit_failure {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {ε ζ : ℝ}
    (h : c.Funded rs vs ε ζ) :
    (Law.uniform (Fin 2)).probability c.bitCount
      (fun bits => (BitAttempt.result (c.bitInput bits)).2 = false) ≤ 1 / 4 := by
  apply le_trans _ (c.failure h)
  apply le_of_eq
  apply probability_bijection (BitWords.draws c.K b)
  intro f
  rw [BitAttempt.result, c.expand_bits f]
  rfl

end BlockFlow.Impl.Finite.AttemptSpec
