import Engine.FixedGridRetryBudget
import BlockFlow.Ipm.Driver.SparseDataSize
import BlockFlow.Impl.Finite.Retry

/-!
# Public limits for retries of a represented system

The row count follows from the existing block support condition.
Bound the variable arithmetic depth by the stored parameters and two
fixed power caps. This bound is set before observing a tape.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Ipm.Driver Engine Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.WordMetric Formalgo Formalgo.Lib.IR Finset

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

-- Sketch: Each represented block is a singleton. Pull its support
-- count back to a row index using the inverse block correspondence.
theorem rows (h : c.Sized) : S.RowSupport c.s := by
  intro i
  have ht := h.support (S.blk i)
  simpa [SaddleSystem.mBlock, rep_blk_filter_eq_singleton S c.d h.rep (S.blk i),
    h.rep.2.1 i] using ht

theorem row_bound (h : c.Sized) (i : ℕ) :
    rowCount (Begin.build c.header.1).1.1 i ≤ c.s := by
  have hr : StaticRep c.a c.d c.n (Begin.build c.header.1).1.1 := by
    simp only [header, Begin.build, setup_eq c.a h.rep]
    exact (prepared_rep c.a h.rep c.n).1
  by_cases hi : i < S.q
  · have he := hr.rowCount ⟨i, hi⟩
    exact he.trans_le (represented_row_bound h.rep (c.rows h) _)
  · have he : (Begin.build c.header.1).1.1.1.length ≤ i :=
      hr.blocks.trans_le (Nat.le_of_not_gt hi)
    have hz : blockAt (Begin.build c.header.1).1.1 i = default := by
      simp [blockAt, Storage.read, Coordinates.read, List.getElem?_eq_none he]
    rw [rowCount, hz]
    exact (Nat.min_le_left _ _).trans (Nat.zero_le _)

noncomputable def powerCap :=
  let p := c.header.1.2.1
  max (inputMetric p) (max (priceNumeratorBound p) (responseNumeratorBound p))

noncomputable def arithmeticBits := c.powerCap.log2 + 1

-- Sketch: A single binary exponent dominates the parameter code
-- and the two numerator bounds for every execution.
theorem limits (h : c.Sized) : Attempt.Limits c.header.1 c.s c.arithmeticBits := by
  have he : c.powerCap ≤ 2 ^ c.arithmeticBits := by
    rw [arithmeticBits, Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  simp only [powerCap, max_le_iff] at he
  exact ⟨fun _ hw => (fits_metric _ _ hw).trans he.1, he.2.1, he.2.2, c.row_bound h⟩

-- Sketch: Apply the tape-independent allowance to the actual program.
theorem work (h : c.Sized) (r : ℕ) (xs : List (Fin 2)) :
    Retry.plan.cost (c.retryInput r xs) ≤
      Retry.budget c.header r c.bitCount c.s c.arithmeticBits :=
  Retry.cost_le _ (c.limits h)

end BlockFlow.Impl.Finite.AttemptSpec
