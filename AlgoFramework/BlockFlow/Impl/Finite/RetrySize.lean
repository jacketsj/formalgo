import BlockFlow.Impl.Finite.ArrayWork

/-!
# A size and iteration bound for retries

A represented attempt spends quadratic local work per iteration,
sparse setup or scan item. Keep the iteration count separate from
the dimensions so that the refinement schedule can pay for both.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Ipm.Driver Engine Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.FixedGrid.Residual BlockFlow.Gen.NaturalSampler

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

private theorem tick_arith (W : ℕ) (hw : 1 ≤ W) :
    W * (12 * W + 93 + 4 * (W + 1)) + (W + 1) * (12 * W + 31) +
      14 * W + 152 + 6 * (W + 1) + 2 * W + 2 * W ≤ 400 * W ^ 2 := by
  cases W with
  | zero => omega
  | succ w => ring_nf; omega

-- Sketch: The tree depths and bisection count are exactly
-- those from the serialized header. No data depend on the tape.
theorem tick_le {W : ℕ} (hw : c.LocalBounds W) :
    trialFee (Begin.build c.header.1).1 c.s c.arithmeticBits ≤ 400 * W ^ 2 := by
  apply le_trans _ (tick_arith W hw.pos)
  simp only [trialFee, Begin.build, Begin.setup, Launch.build, Launch.frame, Launch.split,
    header, primitiveInput, launchInput, shapeFor, samplerParameters, parameters]
  have := hw.top
  have ha := hw.column
  have hb := hw.depth
  have hc := hw.support
  have hd := hw.arithmetic
  gcongr

private theorem retry_arith (K N p q r W : ℕ) (hw : 1 ≤ W) :
    1 + (r * (3 * (K * 2 * W) + 8 + (1 + (K * 2 * (1 + (2 * W + 4) + 5) +
      K * 2 + 5 + (200 * (N + p + q + 1) * W ^ 2 +
      (K * (400 * W ^ 2 + 4) + 5) + 60 * (p + q + 1) * W + 3))) + 3) + 3) + 1 ≤
      500 * (r + 1) * (K + N + p + q + 1) * W ^ 2 := by
  cases W with
  | zero => omega
  | succ w => ring_nf; omega

-- Sketch: Substitute all three allowances and the exact pair count.
-- Both the retry guard and the generation of the words are included.
theorem allowance_le (h : c.Sized) {W : ℕ} (hw : c.LocalBounds W) (r : ℕ) :
    c.allowance r ≤ 500 * (r + 1) * (c.K + S.N + S.p + S.q + 1) * W ^ 2 := by
  apply le_trans _ (retry_arith c.K S.N S.p S.q r W hw.pos)
  have hs := c.setup_le h hw
  have hc := c.scan_le h hw
  have ht := c.tick_le hw
  have hb := hw.draw
  have he : c.header.2.1 = c.K * 2 := rfl
  have hd : c.header.2.2.1 = b := rfl
  simp only [allowance, Retry.budget, Retry.unitWork, Attempt.budget, bitCount,
    he, hd, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  gcongr

end BlockFlow.Impl.Finite.AttemptSpec
