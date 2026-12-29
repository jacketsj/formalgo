import BlockFlow.MaxFlow.Front.Spec
import BlockFlow.MaxFlow.Pack.Cost

/-!
# End-to-end cost of building the packed driver input

The graph encoding contributes three words per edge. Both new
logarithm counts fit a constant multiple of the public bit length.
The vertex label range enters through its logarithm even when most
vertices do not appear in the edge table.
-/

namespace BlockFlow.MaxFlow.Front

open Engine Engine.Library Check

open Formalgo Formalgo.Lib.IR MachineKit.Control

-- Sketch: Compare the leading power of two with the supplied envelope.
private theorem log_bound {x b : Nat} (h : x ≤ 2 ^ b) : x.log2 ≤ b := by
  by_cases hx : x = 0
  · simp [hx]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le hx).trans h)

-- Sketch: Bound the two logarithm arguments separately by powers
-- of two using the same bound for the metric and the edge count.
theorem logs_bound {m M b : Nat} (hm : m ≤ 2 ^ b) (hM : M ≤ 2 ^ b) :
    (m * (M + 1)).log2 ≤ 2 * b + 1 ∧
    (16 * (3 * m + 4) ^ 3 * (M + 3)).log2 ≤ 4 * b + 15 := by
  have hp : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
  constructor
  · apply log_bound
    calc
      _ ≤ 2 ^ b * (2 * 2 ^ b) := Nat.mul_le_mul hm (by omega)
      _ = 2 ^ (2 * b + 1) := by rw [pow_add, Nat.mul_comm 2 b, pow_mul]; ring
  · apply log_bound
    calc
      _ ≤ 16 * (8 * 2 ^ b) ^ 3 * (4 * 2 ^ b) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)) (by omega)
      _ = 2 ^ (4 * b + 15) := by rw [pow_add, Nat.mul_comm 4 b, pow_mul]; ring

-- Sketch: Use the packing metric theorem and bound the two loops
-- by their logarithmic envelopes. Include input encoding exactly once.
theorem total_bound (P : Input) :
    total upper (graph P) ≤ (Pack.labelBits P + 1) * (32 * P.m + 129) := by
  let b := Pack.labelBits P
  have hM := Pack.graph_metric P
  have hm : P.m ≤ 2 ^ b := by
    have h := length_le_inputMetric (graph P)
    change (words (graph P)).length ≤ _ at h
    rw [Pack.graph_length, Pack.count_graph] at h
    exact le_trans (by omega) hM
  obtain ⟨h₁, h₂⟩ := logs_bound hm hM
  have hlabel : (graph P).1.log2 + 1 ≤ b := le_max_left _ _
  have ht := Nat.mul_le_mul_right (10 * P.m + 28) hlabel
  have he := Pack.total_eq (graph P)
  rw [total, Pack.count_graph] at he
  simp only [total, upper, Pack.count_graph]
  change _ ≤ (b + 1) * _
  nlinarith only [h₁, h₂, ht, he, Nat.zero_le (b * P.m), Nat.zero_le b]

end BlockFlow.MaxFlow.Front
