import BlockFlow.Impl.Services.Polylog
import BlockFlow.Impl.Services.Price
import BlockFlow.MaxFlow.Bridge.Installed

/-!
# Original-input bounds for installed requests

The scaled graph can have a large integer size envelope. Its
logarithm is bounded by the public input bit count. Its actual
incidence size is linear in the original number of edges.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Approx.Level BlockFlow.Ipm.Driver

variable (P : Input)

-- Sketch: Apply the logarithmic scale conversion to the normalized
-- problem, whose scale bits already have the public input bound.
theorem scope_log :
    logCount (Online.bound P.normalized.scope.ell) + 1 ≤ 38 * P.inputBits := by
  have h : logCount (Online.bound P.normalized.scope.ell) ≤
      37 * scaleBits P.normalized.decisionScale :=
    cut_logCount_le P.normalized.decisionScale_two_le
  have h1 : 1 ≤ P.inputBits := by unfold inputBits; omega
  have hb := P.normalized_bits
  omega

-- Sketch: The public problem uses at most two active vertices
-- per edge plus the terminals. Charge the bypass edges twice,
-- once in each half of the split graph.
theorem scope_graphFee (coef : ℕ → ℕ) :
    P.normalized.scope.graphFee coef ≤
      15 * (P.m + 1) + coef (Online.bound P.normalized.scope.ell) * (38 * (P.m + 1)) := by
  have hn := P.normalized_size
  have hm : P.normalized.m = P.m := rfl
  unfold Scope.graphFee
  apply Nat.add_le_add
  · simp only [scope, redEdges]; omega
  · apply Nat.mul_le_mul_left
    simp only [scope, redEdges]
    omega

-- Sketch: Absorb the scaling scan and the fixed settings price
-- into the coefficient of the graph allowance.
theorem scope_price {coef : ℕ → ℕ} (hp : Polylog coef) (u : ℕ) :
    ∃ C d : ℕ, ∀ P : Input, P.normalized.scope.graphFee coef + u ≤
      C * (P.m + 1) * P.inputBits ^ d := by
  obtain ⟨K, d, h⟩ := hp.bound
  refine ⟨15 + K * 38 ^ d * 38 + u, d, fun P => ?_⟩
  have h1 : 1 ≤ P.inputBits := by unfold inputBits; omega
  have hd : 1 ≤ P.inputBits ^ d := Nat.one_le_pow _ _ h1
  have hcoef : coef (Online.bound P.normalized.scope.ell) ≤
      K * (38 * P.inputBits) ^ d :=
    (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left P.scope_log _))
  refine (Nat.add_le_add (P.scope_graphFee coef) (le_refl u)).trans ?_
  calc
    _ ≤ 15 * (P.m + 1) * P.inputBits ^ d +
        K * (38 * P.inputBits) ^ d * (38 * (P.m + 1)) +
        u * (P.m + 1) * P.inputBits ^ d :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ hd)
        (Nat.mul_le_mul_right _ hcoef))
        ((Nat.le_mul_of_pos_right _ (Nat.succ_pos P.m)).trans (Nat.le_mul_of_pos_right _ hd))
    _ = _ := by rw [mul_pow]; ring

-- Sketch: The numerical fee is a sum of two monomials in the
-- bit length. Increase both degrees to their maximum.
theorem total_request_price {coef : ℕ → ℕ} (hp : Polylog coef) (u a k : ℕ) :
    ∃ C d : ℕ, ∀ P : Input,
      binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 +
        7480 * P.inputBits ^ 3 * (P.normalized.scope.graphFee coef + u) ≤
      C * (P.m + 1) * P.inputBits ^ d := by
  obtain ⟨K, d, h⟩ := scope_price hp u
  refine ⟨binaryFactor a k + 7480 * K, max 31 (3 + d), fun P => ?_⟩
  have h1 : 1 ≤ P.inputBits := by unfold inputBits; omega
  rw [Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_left _ _))
  · refine (Nat.mul_le_mul_left _ (h P)).trans ?_
    calc
      _ = 7480 * K * (P.m + 1) * P.inputBits ^ (3 + d) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right _ _))

end BlockFlow.MaxFlow.Input
