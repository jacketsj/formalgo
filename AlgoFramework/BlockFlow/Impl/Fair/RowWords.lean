import BlockFlow.Impl.Fair.TraceSums
import BlockFlow.Impl.Finite.RationalService
import BlockFlow.Spec.EvalRatGather
import Engine.RationalSegmentExact

/-!
# Fair-cut scans on segmented rational arrays

Long scans use the global denominator. Short transpose rows allow
unrelated denominators. Both cases supply the same safety contract
on every prefix of the physical traversal.
-/

namespace BlockFlow.Impl.Fair.RowWords

open Engine Engine.RationalWords Engine.RationalWords.SegmentSums
open BlockFlow.Gen BlockFlow.Spec BlockFlow.Impl.Finite.RationalService

variable {n m d l w W D : ℕ} {f : Fin m → ℚ}

-- Sketch: Move the current addition into the initial accumulator.
theorem sum_eval (xs : List (Fin m)) (a : ℚ) :
    evalRat (sumListM a f xs) = some (a + (xs.map f).sum) := by
  induction xs generalizing a with
  | nil => simp [sumListM]
  | cons i xs ih =>
    rw [sumListM, List.foldlM_cons, evalRat_bind]
    change evalRat (sumListM (a + f i) f xs) = _
    rw [ih, List.map_cons, List.sum_cons, add_assoc]

theorem sum_zero (xs : List (Fin m)) :
    evalRat (sumListM 0 f xs) = some (xs.map f).sum := by
  rw [sum_eval, zero_add]

variable (r : Fin n → List (Fin m))

-- Sketch: Each prefix is itself a short membership row.
theorem short (hf : ∀ i, RatWidth w (f i)) (hw : w ≤ W)
    (hr : ∀ j, 1 + (r j).length * (w + 1) ≤ W) :
    Safe r f (2^W) := by
  refine ⟨fun i => Guard.within_of_fits (width_fits ((hf i).mono hw)) le_rfl, ?_⟩
  intro j k
  have ht : ((r j).take k).length ≤ (r j).length := by simp
  have hx := Trace.sparse ((r j).take k) hf
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _).trans (hr j))
  exact Guard.within_of_fits (width_fits (hx.post _ (sum_zero _))) le_rfl

-- Sketch: A prefix cannot exceed the row length. Use the same
-- denominator and count scale for each prefix.
theorem grid (hf : Trace.Cells D w f) (hd : GridSize d D)
    (hr : ∀ j, (r j).length ≤ 2 ^ l) (hw : d + (l + w) + 1 ≤ W) :
    Safe r f (2^W) := by
  refine ⟨fun i => Guard.within_of_fits (width_fits (((hf i).width hd).mono
    (show d + w + 1 ≤ W by omega))) le_rfl, ?_⟩
  intro j k
  have ht : ((r j).take k).length ≤ (r j).length := by simp
  have hx := Trace.common ((r j).take k) hf hd (ht.trans (hr j)) hw
  exact Guard.within_of_fits (width_fits (((hx.post _ (sum_zero _)).width hd).mono hw)) le_rfl

-- Sketch: Identify every output coordinate on the successful gather.
theorem gather_eval :
    evalRat (Method.gather (fun j => sumListM 0 f (r j))) =
      some (fun j => ((r j).map f).sum) :=
  evalRat_gather fun j => sum_zero (r j)

end BlockFlow.Impl.Fair.RowWords
