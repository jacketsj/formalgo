import BlockFlow.MaxFlow.Bridge.WordEnvelope

/-! # Public scale of the original natural input

The wide-value simulator will use the bit length of the funded
natural input to choose its block width. The original label range,
the public cap and the entire digital tape all enter this estimate.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine Formalgo Formalgo.Lib.IR Input.Resource

-- Sketch: Use the existing selector and tape envelope with one extra
-- bit to cover the shift by two in the compiler's value polynomial.
theorem funded_scale (a : ℕ) :
    ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
      let u := C * (Pack.labelBits P + 1) ^ d
      inputMetric (funded P a xs) + 2 ≤ 2 ^ u ∧ tapeLength P a ≤ (P.m + 1) * u := by
  obtain ⟨A, b, ht⟩ := (tape_linear a).bound
  obtain ⟨E, f, he⟩ := selector a
  obtain ⟨C, d, h⟩ := common_factor 0 A b 0 0 E f 1 1
  refine ⟨C, d, fun P xs hlen => ?_⟩
  obtain ⟨ht', hw, _⟩ := h P
  have hm := metric_bound P a xs (reserve P a)
  have hu := he P
  rw [← hlen] at hu
  have hp : bits P a (reserve P a) xs.length + 2 ≤ C * (Pack.labelBits P + 1) ^ d := by
    simp only [Nat.one_mul] at hw
    omega
  refine ⟨?_, (ht P).trans ht'⟩
  unfold funded
  calc
    inputMetric (input P a (2 ^ reserve P a) xs) + 2 ≤
        2 ^ bits P a (reserve P a) xs.length + 2 := Nat.add_le_add_right hm _
    _ ≤ 2 ^ (bits P a (reserve P a) xs.length + 2) := by
      rw [pow_add]
      have hpos : 1 ≤ 2 ^ bits P a (reserve P a) xs.length := Nat.pow_pos (by decide)
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hp

end BlockFlow.MaxFlow.WordFlow
