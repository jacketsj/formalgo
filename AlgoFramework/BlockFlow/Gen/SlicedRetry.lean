import Engine.SlicedRetrySpec
import BlockFlow.Gen.BitWords

/-!
# Exact amplification with adjacent slices of a single bit tape

No seed is reused. Reindexing by the rectangular array of bits
exhibits the independent attempts, including the empty horizon.
-/

namespace BlockFlow.Gen

open Engine Engine.SlicedRetry Engine.Stochastic Engine.Independent

variable {P A : Type} [Inhabited A] (f : P × List ℕ → A × Bool) (p : P)

def repeated (k n : ℕ) (xs : List (Fin 2)) :=
  observe (run f (p, k, n, xs.map Fin.val))

theorem repeated_ofFn (k n : ℕ) (g : Fin (k * n) → Fin 2) :
    repeated f p k n (List.ofFn g) =
      (Process.retry (attempt f p)).run (List.ofFn (BitWords.group _ k n g)) none := by
  rw [repeated, List.map_ofFn]
  exact run_eq f p k n g

-- Sketch: Reindex by contiguous rows, then use the exact product
-- formula for a sequence of identically distributed retries.
theorem repeated_none (k n : ℕ) :
    (Law.uniform (Fin 2)).probability (k * n) (fun xs => repeated f p k n xs = none) =
      (Law.uniform (Fin 2)).probability n
        (fun xs => observe (f (p, xs.map Fin.val)) = none) ^ k := by
  classical
  let q := @attempt P A f p n
  let Q (xs : List (Fin n → Fin 2)) := (Process.retry q).run xs none = none
  rw [probability_bijection (BitWords.group (Fin 2) k n) _ Q
    (by intro g; rw [repeated_ofFn])]
  unfold Q
  rw [Process.retry_none, ← Algo.event_uniform_fun_gen n]
  simp only [q, attempt, BitWords.encode, List.map_ofFn, Function.comp_def]

-- Sketch: Every successful attempt is made on a row of exactly
-- the required length. The retry process returns one such output.
theorem repeated_sound (n : ℕ) (goal : A → Prop)
    (h : ∀ xs : List (Fin 2), xs.length = n → ∀ y,
      observe (f (p, xs.map Fin.val)) = some y → goal y)
    (k : ℕ) (xs : List (Fin 2)) (hlen : xs.length = k * n)
    {y : A} (hy : repeated f p k n xs = some y) : goal y := by
  let g : Fin (k * n) → Fin 2 := fun i => xs[i.val]'(by rw [hlen]; exact i.isLt)
  have he : xs = List.ofFn g := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi _
      simp [g]
  rw [he, repeated_ofFn] at hy
  apply Process.retry_support (attempt f p) goal _ _ hy
  intro row v hv
  apply h (List.ofFn row) (by simp) v
  rw [List.map_ofFn]
  exact hv

end BlockFlow.Gen
