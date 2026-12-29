import Engine.WordMetric
import BlockFlow.MaxFlow.Bridge.WideDensity

set_option linter.all false

/-! # Word length for a circuit solver

The public input scale includes the sizes of the original numeric
records and circuit descriptions, and may also include a degree bound.
Once their encoded words and length fit a polynomial in this scale,
the TD selector gives the desired word length for the same program.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.CircuitWidth

open Formalgo Formalgo.Lib.IR

variable {Instruction : Nat → Type*} {PC Input Output : Type*}
    [Fintype PC] [Code Input Nat]

-- Sketch: raise the ceiling-logarithm bound to the metric's
-- polynomial exponent, then apply the existing TD selector estimate.
theorem wordSize_le_degree (m : TDAlgorithm Instruction PC Input Output)
    (x : Input) (N D k : Nat)
    (h : inputMetric x ≤ (max N D) ^ k) :
    m.wordSize x ≤ (m.width + m.scale * (k + 1)) * (Nat.clog 2 (max N D) + 1) := by
  let b := Nat.clog 2 (max N D)
  have hmetric : inputMetric x ≤ 2 ^ (k * (b + 1)) := by
    calc
      _ ≤ (max N D) ^ k := h
      _ ≤ (2 ^ b) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
      _ = 2 ^ (k * b) := by rw [← pow_mul, Nat.mul_comm b k]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k (Nat.le_succ b))
  exact (Engine.WordMetric.wordSize_le m x hmetric).trans
    (BlockFlow.MaxFlow.WordFlow.selector_scale m.width m.scale k b)

/-- A degree bounded by a fixed polynomial in the other input data
can be absorbed into the same logarithmic word-length estimate. -/
-- Sketch: bound the maximum scale by N raised to max 1 c and
-- apply the first theorem to the enlarged exponent and base N.
theorem wordSize_le_polynomial_degree (m : TDAlgorithm Instruction PC Input Output)
    (x : Input) (N D k c : Nat) (hN : 2 ≤ N)
    (hD : D ≤ N ^ c) (h : inputMetric x ≤ (max N D) ^ k) :
    m.wordSize x ≤ (m.width + m.scale * ((max 1 c) * k + 1)) * (Nat.clog 2 N + 1) := by
  have hN1 : 0 < N := by omega
  have hmax : max N D ≤ N ^ max 1 c := by
    apply max_le
    · simpa only [pow_one] using Nat.pow_le_pow_right hN1 (le_max_left 1 c)
    · exact hD.trans (Nat.pow_le_pow_right hN1 (le_max_right 1 c))
  have hmetric : inputMetric x ≤ (max N N) ^ ((max 1 c) * k) := by
    calc
      _ ≤ (max N D) ^ k := h
      _ ≤ (N ^ max 1 c) ^ k := Nat.pow_le_pow_left hmax _
      _ = _ := by rw [← pow_mul, max_self]
  simpa only [max_self] using wordSize_le_degree m x N N ((max 1 c) * k) hmetric

end Formalgo.Algorithms.BlockConvexFlow.CircuitWidth
