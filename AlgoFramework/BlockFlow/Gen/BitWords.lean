import Engine.BitWordsPairs
import BlockFlow.Algo.AttemptBound

/-!
# Uniformity of fixed-width draw tapes

Reindex the finite uniform event by the loader's exact bijection.
This proof uses rational probabilities, so there is no conversion
or approximation loss in changing the alphabet.
-/

namespace BlockFlow.Gen

open Engine Engine.FixedGrid.Storage Engine.Independent

-- Sketch: The equivalence preserves both the cardinality of the
-- filtered set and the common denominator of the uniform law.
theorem probability_bijection {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {m n : ℕ}
    (e : (Fin m → A) ≃ (Fin n → B)) (P : List A → Prop) (Q : List B → Prop)
    (he : ∀ f, P (List.ofFn f) ↔ Q (List.ofFn (e f))) :
    (Law.uniform A).probability m P = (Law.uniform B).probability n Q := by
  classical
  rw [← Algo.event_uniform_fun_gen m P, ← Algo.event_uniform_fun_gen n Q,
    Law.uniform_event, Law.uniform_event, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by intro f; simpa using he f)

def bitWords (k b : ℕ) (xs : List (Fin 2)) :=
  BitWords.build (k * 2, b, 2 ^ b, xs.map Fin.val)

def pairWords {D : ℕ} (xs : List (Fin D × Fin D)) :=
  packDraws (xs.map fun z => (z.1.val, z.2.val))

theorem bitWords_ofFn (k b : ℕ) (f : Fin (k * 2 * b) → Fin 2) :
    bitWords k b (List.ofFn f) = pairWords (List.ofFn (BitWords.draws k b f)) := by
  rw [bitWords, List.map_ofFn]
  exact BitWords.build_draws k b f

-- Sketch: On an input of exactly the requested bit length, the
-- charged conversion gives the same word sequence as the abstract
-- paired draw tape for every predicate on the final buffer.
theorem bitWords_law (k b : ℕ) (P : List ℕ → Prop) :
    (Law.uniform (Fin 2)).probability (k * 2 * b) (fun xs => P (bitWords k b xs)) =
    (Law.uniform (Fin (2 ^ b) × Fin (2 ^ b))).probability k (fun xs => P (pairWords xs)) :=
  probability_bijection (BitWords.draws k b) _ _ (by intro f; rw [bitWords_ofFn])

end BlockFlow.Gen
