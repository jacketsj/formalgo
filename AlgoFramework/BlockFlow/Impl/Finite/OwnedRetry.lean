import Engine.FixedGridOwnedRetry
import BlockFlow.Impl.Finite.ArrayWork

/-!
# Owned retries on the represented sparse system

The row and column payloads count the same incidences via the
represented block equivalence. Thus a fresh copy for the numerical
callback fits the original setup budget up to a constant factor.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Ipm.Driver Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Gen.NaturalSampler

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

-- Sketch: Matching keys and weights have the same lengths by
-- construction. The represented sparse matrix identifies row and
-- column totals, including zero rows.
theorem matched (h : c.Sized) : Retry.Matched c.header := by
  constructor
  · change (compactColumns c.d c.n).keys.flatten.length ≤
      (compactColumns c.d c.n).rows.flatten.length
    simp [Columns.keys, Columns.rows, List.length_flatten, List.map_ofFn, Function.comp_def]
  · let e : Fin S.q ≃ Fin S.N := ⟨c.d.coord, S.blk, h.rep.1, h.rep.2.1⟩
    change (List.ofFn (rowFields c.d c.n)).flatten.length ≤
      (compactColumns c.d c.n).rows.flatten.length
    simp only [List.length_flatten, Columns.lengths, List.map_ofFn, Function.comp_def,
      rowFields, List.length_ofFn, List.sum_ofFn]
    change (∑ i, c.d.rowLen (e i)) ≤ ∑ j, c.d.colLen j
    rw [represented_total_entries h.rep, Equiv.sum_comp e]
  · simp [header, primitiveInput, Segments.countEncode]

theorem owned_cost (h : c.Sized) (r : ℕ) (xs : List (Fin 2)) :
    Retry.ownedPlan.cost (c.retryInput r xs) ≤ 4 * c.allowance r :=
  (Retry.owned_cost _ (c.limits h)).trans (Retry.owned_le _ _ _ _ _ (c.matched h))

def readFlag (y : Storage.Dynamic × ℕ) : Option Storage.Dynamic :=
  if y.2 = 1 then some y.1 else none

theorem readFlag_eq (y : Storage.Dynamic × Bool) :
    readFlag (FlagRetry.encode y) = SlicedRetry.observe y := by
  rcases y with ⟨z, b⟩
  cases b <;> rfl

-- Sketch: Transfer both the observed result and the unconditional
-- soundness predicate to the same counted natural-word controller.
theorem owned_pathwise (h : c.Sized) (r : ℕ) (xs : List (Fin 2))
    (hx : xs.length = r * c.bitCount) :
    Retry.ownedPlan.kernel.Meets (c.retryInput r xs)
      (fun y => readFlag y = c.solve r xs ∧ ∀ t, readFlag y = some t → c.valid t)
      (4 * c.allowance r) := by
  apply (Retry.ownedPlan.correct _).weaken _ (c.owned_cost h r xs)
  rintro _ rfl
  rw [Retry.flag_eq, readFlag_eq]
  exact ⟨rfl, fun _ ht => c.solve_sound h r xs hx ht⟩

end BlockFlow.Impl.Finite.AttemptSpec
