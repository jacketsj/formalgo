import BlockFlow.Spec.Ops

/-!
# Exact replies preserve scalar charges

D12. Link to the proof-bearing exact service before using properties
of computed values in the price of a continuation.
-/

namespace BlockFlow.Spec

open Engine

-- Sketch: Each case makes one request with the same fee. Projecting
-- away the proof of the answer is pure.
theorem exact_within (hCost : ℕ) (q : OpQ ℝ) :
    (exact q).Within (opFee hCost) (opFee hCost q) := by
  cases q <;> exact fun _ => Nat.le_refl _

-- Sketch: Use the pointwise allowance in the framework link rule.
theorem link_exact_within {A : Type} {p : Method (OpRet ℝ) A} {hCost b : ℕ}
    (h : p.Within (opFee hCost) b) : (p.link exact).Within (opFee hCost) b :=
  h.link exact (exact_within hCost)

end BlockFlow.Spec
