import BlockFlow.Approx.Level.BoundsCounts
import Engine.Library.CeilLogPlan

/-!
# Materializing exact round and depth counts

Choose the public capacity envelope W=B+1 and per-game risk
δ=(B+1)⁻ʳ. Under these choices the two real ratios in the prescribed
round/depth schedule are natural integers. Evaluate their exact
ceiling logarithms using the verified integer plan.
-/

namespace BlockFlow.Impl.Level

open Engine Engine.Library BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level

/-- Natural ratio against the prescribed game potential threshold. -/
def roundRatio (n m B r : ℕ) : ℕ :=
  4 * n ^ 2 * m * (n + 1) ^ 2 * (B + 1) ^ (r + 1)

/-- Natural ratio against the last nonzero parent-volume threshold. -/
def depthRatio (n m B : ℕ) : ℕ := 2 * n * m * (B + 1)

/-- Iterative integer power with an explicit multiplication count. -/
def riskPowerPlan (b : ℕ) : ℕ → Charged ℕ
  | 0 => ⟨1, 0⟩
  | j + 1 => (riskPowerPlan b j).thenDo fun x => Charged.pay 1 (x * b)

-- Sketch: Induction on the public exponent gives both the repeated
-- multiplication value and its exact number of steps.
theorem riskPowerPlan_spec (b j : ℕ) :
    (riskPowerPlan b j).value = b ^ j ∧ (riskPowerPlan b j).cost = j := by
  induction j with
  | zero => simp [riskPowerPlan]
  | succ j ih => simp [riskPowerPlan, ih.1, ih.2, pow_succ]

/-- Public integer game and recursion counts. -/
structure LevelCounts where
  rounds : ℕ
  depth : ℕ

/-- Evaluate the exact integer schedule; only logarithms and the power
of the public risk base are nonconstant-size arithmetic loops. -/
def levelCountsPlan (n m B r : ℕ) : Charged LevelCounts :=
  let nl := ceilLogPlan (n + 1)
  let pw := riskPowerPlan (B + 1) (r + 1)
  let ratio := 4 * n ^ 2 * m * (n + 1) ^ 2 * pw.value
  let rl := ceilLogPlan ratio
  let dl := ceilLogPlan (depthRatio n m B)
  let T := max 3 (138240 * (2 * (3 * nl.value + 3)) * rl.value)
  ⟨⟨T, 12 * T * dl.value⟩, 32 + pw.cost + nl.cost + rl.cost + dl.cost⟩

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

-- Sketch: Substitute the public W and δ and clear the positive
-- denominators. The real ratio is exactly the natural expression.
theorem roundRatio_exact (B r : ℕ) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    (n : ℝ) * p.M / (cmgZeta n * p.δ) = (roundRatio n m B r : ℝ) := by
  unfold Params.M cmgZeta roundRatio
  rw [hW, hδ]
  push_cast
  rw [pow_succ]
  field_simp
  ring

-- Sketch: Twice the public mass envelope is the ratio to one half.
theorem depthRatio_exact (B : ℕ) (hW : p.W = (B : ℝ) + 1) :
    p.M / (1 / 2 : ℝ) = (depthRatio n m B : ℝ) := by
  unfold Params.M depthRatio
  rw [hW]
  push_cast
  ring

-- Sketch: Substitute the integer ratios into the ceiling-halving
-- formulas and evaluate their verified natural logarithms.
theorem levelCountsPlan_value (B r : ℕ) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    (levelCountsPlan n m B r).value = ⟨p.T, p.depth⟩ := by
  have hT : p.T = max 3 (138240 * (2 * (3 * Nat.clog 2 (n + 1) + 3)) *
      Nat.clog 2 (roundRatio n m B r)) := by
    unfold Params.T cmgRoundBudget cmgLambdaNat halvingsFor
    rw [roundRatio_exact p B r hW hδ, Nat.ceil_natCast]
  have hD : p.depth = 12 * p.T * Nat.clog 2 (depthRatio n m B) := by
    unfold Params.depth halvingsFor
    rw [depthRatio_exact p B hW, Nat.ceil_natCast]
  simp only [levelCountsPlan, ceilLogPlan_value, (riskPowerPlan_spec _ _).1]
  change LevelCounts.mk (max 3 (138240 * (2 * (3 * Nat.clog 2 (n + 1) + 3)) *
    Nat.clog 2 (roundRatio n m B r))) (12 * max 3 (138240 *
      (2 * (3 * Nat.clog 2 (n + 1) + 3)) * Nat.clog 2 (roundRatio n m B r)) *
      Nat.clog 2 (depthRatio n m B)) = _
  rw [← hT, ← hD]

-- Sketch: Charge the verified ceiling-log algorithms and the public
-- integer expression evaluation, including its risk-exponent power.
theorem levelCountsPlan_cost (B r n m : ℕ) :
    (levelCountsPlan n m B r).cost ≤
      48 + r + 2 * Nat.clog 2 (n + 1) +
        2 * Nat.clog 2 (roundRatio n m B r) + 2 * Nat.clog 2 (depthRatio n m B) := by
  have h₁ := ceilLogPlan_cost (n + 1)
  have h₂ := ceilLogPlan_cost (roundRatio n m B r)
  have h₃ := ceilLogPlan_cost (depthRatio n m B)
  change 32 + (riskPowerPlan (B + 1) (r + 1)).cost + (ceilLogPlan (n + 1)).cost +
    (ceilLogPlan (4 * n ^ 2 * m * (n + 1) ^ 2 *
      (riskPowerPlan (B + 1) (r + 1)).value)).cost + (ceilLogPlan (depthRatio n m B)).cost ≤ _
  rw [(riskPowerPlan_spec _ _).1, (riskPowerPlan_spec _ _).2]
  change 32 + (r + 1) + (ceilLogPlan (n + 1)).cost + (ceilLogPlan (roundRatio n m B r)).cost +
    (ceilLogPlan (depthRatio n m B)).cost ≤ _
  omega

end BlockFlow.Impl.Level
