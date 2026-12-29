import BlockFlow.MaxFlow.Normalize
import BlockFlow.MaxFlow.RefineSearchWork

/-!
# Input-level scalar bound for the nested refinement calls

D27. Compact vertex labels before sizing the IPM schedule. The
estimate for the refinement calls then depends only on edge count
and maximum capacity, even for isolated terminals and empty graphs.
The cost of constructing the numbering and recovering the answer
belongs to the separate input and certificate traversals.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen

variable (P : Input)

/-- Logarithmic input parameter for the normalized threshold problems. -/
def inputBits : ℕ :=
  4 + 3 * Nat.clog 2 (3 * P.m + 4) + Nat.clog 2 (P.capMax + 3)

-- Sketch: Normalization uses at most 2m+2 vertices and changes the
-- capacity maximum by at most one. Bound each factor by a power of two.
theorem normalized_bits : scaleBits P.normalized.decisionScale ≤ P.inputBits := by
  have hn : P.normalized.n + P.normalized.m + 2 ≤ 3 * P.m + 4 := by
    change P.normalized.n + P.m + 2 ≤ _
    have := P.normalized_size
    omega
  have hc : P.normalized.capMax + 2 ≤ P.capMax + 3 := by
    have := P.normalized_capMax
    omega
  have hr : P.normalized.decisionScale ≤
      ((16 * (3 * P.m + 4) ^ 3 * (P.capMax + 3) : ℕ) : ℝ) := by
    unfold decisionScale
    push_cast
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _)
        (by norm_num)) (by exact_mod_cast hc) (by positivity) (by positivity)
  apply Nat.clog_le_of_le_pow
  refine (Nat.ceil_le.mpr hr).trans ?_
  rw [inputBits, pow_add, pow_add, Nat.mul_comm 3 (Nat.clog _ _), pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 16
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3))
    (Nat.le_pow_clog (by decide) _)

-- Sketch: Apply search_refinement_work with the actual positive
-- instance and complete the bound using only input statistics.
theorem normalized_refinement_work (c hCost : ℕ)
    {fee : P.normalized.SearchState → P.normalized.SearchState → ℕ}
    (hfee : ∀ (s : P.normalized.SearchState) (hmore : s.lo < s.hi)
      (reply : P.normalized.DecisionReply s.mid),
      (fee s (s.update hmore reply) : ℝ) ≤ P.normalized.queryAllowance s.mid
        (s.mid_le_capSum hmore) P.normalized_positive (c + 1) hCost)
    {t : P.normalized.SearchState} {n : ℕ}
    (p : P.normalized.searchDynamics.Path fee SearchState.start t n) :
    (n : ℝ) ≤ refineFactor (c + 1) hCost * (4 * ((P.m : ℝ) + 1)) *
      (P.inputBits : ℝ) ^ 30 := by
  have hn : P.normalized.n + P.normalized.m + 2 ≤ 4 * (P.m + 1) := by
    change P.normalized.n + P.m + 2 ≤ _
    have := P.normalized_size
    omega
  refine (P.normalized.search_refinement_work P.normalized_positive c hCost hfee p).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (refineFactor_nonneg _ _))
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast P.normalized_bits) 30)
    (by positivity) (mul_nonneg (refineFactor_nonneg _ _) (by positivity))

end BlockFlow.MaxFlow.Input
