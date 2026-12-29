import BlockFlow.MaxFlow.Driver.Capped
import BlockFlow.MaxFlow.NormalizedWork

/-!
# Uniform price for the entire guarded numerical search

Count scalar requests along every path, charging the designated
high-cost primitives at their supplied rate. The bit length in the
public bound depends only on the original number of edges and maximum
capacity. Integer work, memory and tape construction are separate.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop


-- Sketch: Replace each reduced dimension by twice the public size,
-- then absorb the linear trim and grid terms into the dispatch power.
theorem capped_step_le (k b : ℕ) (hb : 1 ≤ b) :
    stepFee P.n P.redEdges P.redEdges (P.cappedFee k b) (P.roundGridAskBudget b) ≤
      (k + 8000) * (P.n + P.m + 2) * b ^ 27 := by
  let s := P.n + P.m + 2
  have hr : P.redEdges ≤ 2 * s := by unfold redEdges s; omega
  have hn : P.n ≤ s := by unfold s; omega
  have hs : 1 ≤ s := by unfold s; omega
  have hl : s * b ≤ s * b ^ 27 :=
    Nat.mul_le_mul_left s (Nat.le_self_pow (by decide) _)
  have hsb : s ≤ s * b := by simpa using Nat.mul_le_mul_left s hb
  have h1 : 20 * (75 * b + 2) * (2 * P.redEdges) ≤ 6160 * (s * b) := by
    calc
      _ ≤ 20 * (77 * b) * (2 * (2 * s)) := by gcongr; omega
      _ = _ := by ring
  have h2 : P.roundGridAskBudget b ≤ 912 * (s * b) := by
    unfold roundGridAskBudget
    calc
      _ ≤ 2 * s * (304 * b) + s * (304 * b) := by gcongr <;> omega
      _ = _ := by ring
  change _ ≤ (k + 8000) * s * b ^ 27
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 8000]
  apply max_le
  · unfold cappedFee staticAskBudget dispatchFee
    change _ + (_ + (_ + k * s * b ^ 27)) ≤ _
    omega
  · omega

-- Sketch: At most 22b stages, with at most 170b actions each.
theorem loop_fuel_le (b : ℕ) (hb : 1 ≤ b) :
    (loopLimits b).fuel ≤ 3740 * b ^ 2 := by
  unfold Limits.fuel loopLimits
  calc
    _ ≤ (22 * b) * (170 * b) := by dsimp; gcongr <;> omega
    _ = _ := by ring

/-- Worst-case scalar fee before returning to the public verifier. -/
noncomputable def searchFee (k : ℕ) :=
  let b := scaleBits P.decisionScale
  (P.searchBudget + 1) * P.thresholdFee b (P.cappedFee k b)

-- Sketch: Multiply the worst action allowance by the full loop and
-- search counts. The initial state is built once per threshold.
theorem searchFee_le (k : ℕ) :
    P.searchFee k ≤ 7500 * (k + 8000) * (P.n + P.m + 2) *
      (scaleBits P.decisionScale) ^ 30 := by
  let b := scaleBits P.decisionScale
  let s := P.n + P.m + 2
  have hb : 1 ≤ b := scaleBits_pos P.decisionScale_two_le
  have hq : P.searchBudget + 1 ≤ 2 * b := by
    have : P.searchBudget ≤ b := P.searchBudget_le_bits
    omega
  have hi : P.redEdges * 6 + 5 ≤ 10 * (k + 8000) * s * b ^ 29 := by
    have hl : 1 ≤ b ^ 29 := Nat.one_le_pow _ _ hb
    calc
      _ ≤ 10 * (0 + 8000) * s * 1 := by unfold redEdges s; omega
      _ ≤ _ := by gcongr; omega
  unfold searchFee thresholdFee
  calc
    _ ≤ (2 * b) * (10 * (k + 8000) * s * b ^ 29 +
        (3740 * b ^ 2) * ((k + 8000) * s * b ^ 27)) := by
      exact Nat.mul_le_mul hq (Nat.add_le_add hi (Nat.mul_le_mul
        (loop_fuel_le b hb) (P.capped_step_le k b hb)))
    _ = _ := by dsimp [s, b]; ring

-- Sketch: The compact instance has at most two endpoints per edge
-- plus the two terminals, even when the label range is very large.
theorem normalized_searchFee_le (k : ℕ) :
    P.normalized.searchFee k ≤ 30000 * (k + 8000) * (P.m + 1) * P.inputBits ^ 30 := by
  have hn : P.normalized.n + P.normalized.m + 2 ≤ 4 * (P.m + 1) := by
    change P.normalized.n + P.m + 2 ≤ _
    have := P.normalized_size
    omega
  refine (P.normalized.searchFee_le k).trans ?_
  calc
    _ ≤ 7500 * (k + 8000) * (4 * (P.m + 1)) * P.inputBits ^ 30 := by
      have := P.normalized_bits
      gcongr
    _ = _ := by ring

end BlockFlow.MaxFlow.Input
