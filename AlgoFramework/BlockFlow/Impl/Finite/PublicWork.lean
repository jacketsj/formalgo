import BlockFlow.Impl.Finite.ParameterMetric
import BlockFlow.Impl.Finite.RetrySize

/-!
# Public scales for one finite solver

Both sampler heights follow from the same dimension estimate.
The parameters and arithmetic numerators determine a local word
bound that does not depend on any individual weight or draw.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim BlockFlow.Gen.NaturalSampler

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

-- Sketch: The top tree has two copies of the columns and one
-- leaf per represented block. One extra bit pays for duplication.
theorem top_height (h : c.Sized) :
    height (S.p + S.q + S.p) ≤ (c.k + 20) * scaleBits c.R + 1 := by
  have hu := h.dimension.trans h.upper
  rw [← gridAt_cast] at hu
  have hd : S.N + S.p ≤ gridAt c.R (c.k + 20) := by exact_mod_cast hu
  apply Nat.clog_le_of_le_pow
  rw [pow_succ, represented_block_count h.rep]
  unfold gridAt at hd
  omega

/-- A public upper bound for the local cost parameters on a grid
with exponent g. The row support may be larger than the bit width. -/
noncomputable def width (R : ℝ) (k g s : ℕ) : ℕ :=
  s + (6 * g + 100 * k + 4096) * scaleBits R

theorem localBounds (h : c.Sized) (hg : 106 * c.k + 3286 ≤ c.g)
    (hb : b ≤ (34 * c.k + 1272) * scaleBits c.R) :
    c.LocalBounds (width c.R c.k c.g c.s) := by
  have ht := c.top_height h
  have hq : height S.q ≤ height (S.p + S.q + S.p) :=
    Nat.clog_mono_right 2 (by omega)
  have ha := c.arithmetic_le h hg
  have hp := scaleBits_pos h.scale
  unfold width
  constructor <;> (try unfold scalarGridDepth) <;> ring_nf at ha hb ht hq ⊢ <;> omega

-- Sketch: The common exponent covers all three stages. No term
-- multiplies the system dimension by the number of iterations.
theorem public_work (h : c.Sized) (hg : 106 * c.k + 3286 ≤ c.g)
    (hb : b ≤ (34 * c.k + 1272) * scaleBits c.R) (r : ℕ) (xs : List (Fin 2)) :
    Engine.FixedGrid.Storage.Retry.plan.cost (c.retryInput r xs) ≤
      500 * (r + 1) * (c.K + S.N + S.p + S.q + 1) *
        width c.R c.k c.g c.s ^ 2 :=
  (c.work h r xs).trans (c.allowance_le h (c.localBounds h hg hb) r)

end BlockFlow.Impl.Finite.AttemptSpec
