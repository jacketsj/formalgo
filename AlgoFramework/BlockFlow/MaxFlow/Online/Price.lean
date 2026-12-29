import BlockFlow.MaxFlow.Online.Public

/-!
# Worst-case fees for public online search

Separate the scalar term from the number of numerical service
requests. In particular, a common per-call allowance can be
substituted without certifying the success of any reply.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

/-- A uniform question count, including the possible final readout. -/
noncomputable def serviceLimit :=
  (P.searchBudget + 1) * (loopLimits (scaleBits P.decisionScale)).fuel

-- Sketch: Use the search bit bound and quadratic stage schedule.
theorem serviceLimit_le : P.serviceLimit ≤ 7480 * (scaleBits P.decisionScale) ^ 3 := by
  let b := scaleBits P.decisionScale
  have hb : 1 ≤ b := scaleBits_pos P.decisionScale_two_le
  have hs : P.searchBudget ≤ b := P.searchBudget_le_bits
  have h : P.searchBudget + 1 ≤ 2 * b := by omega
  unfold serviceLimit
  exact (Nat.mul_le_mul h (loop_fuel_le b hb)).trans (by dsimp [b]; exact le_of_eq (by ring))

-- Sketch: Expand the per-threshold price and distribute across all
-- search queries. The initial and final integer maps use no service.
theorem onlineM_priced {V : Type} [Inhabited V] (hCost k c : ℕ) :
    (onlineM (V := V) hCost k (Check.graph P)).Within (price hCost c)
      (P.normalized.searchFee k + P.normalized.serviceLimit * c) := by
  rw [onlineM, P.readGraph_pack _ (pack_valid _)]
  have h := P.normalized.onlineSearch_within (V := V) hCost k _ _ c
    P.normalized.endpoints_eq P.normalized.capacities_eq
  rw [onlineThresholdFee, Nat.mul_add, ← Nat.mul_assoc _ _ c] at h
  exact h.bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Both service counts are measured on the compact instance.
-- Control its scale using the original input statistics.
theorem onlineM_within {V : Type} [Inhabited V] (hCost k c : ℕ) :
    (onlineM (V := V) hCost k (Check.graph P)).Within (price hCost c)
      (30000 * (k + 8000) * (P.m + 1) * P.inputBits ^ 30 + 7480 * P.inputBits ^ 3 * c) := by
  apply (P.onlineM_priced hCost k c).mono
  exact Nat.add_le_add (P.normalized_searchFee_le k) (Nat.mul_le_mul_right _
    (P.normalized.serviceLimit_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      P.normalized_bits 3))))

end BlockFlow.MaxFlow.Input
