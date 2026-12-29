import BlockFlow.MaxFlow.Locate.Replay
import BlockFlow.MaxFlow.SearchRisk
import BlockFlow.Ipm.Driver.HierarchyDriver

/-!
# Assigning the local failure allowance

Pay for the extra readout by two additional powers of the
decision scale across the outer search. At each refinement the
hierarchy and the retries share the per-threshold allowance.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Gen BlockFlow.Ipm.Driver
open scoped ENNReal

/-- The same per-refinement risk as the bounded hierarchy and
linear solve model, including the complete retry schedule. -/
noncomputable def improveRisk (a : ℕ) :=
  cutRisk P.decisionScale a +
    ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries P.decisionScale a)

-- Sketch: The action cap agrees with the chosen schedule for any
-- starting point and curvature parameter. Add the two half-budgets.
theorem queryRisk_le (hcap : ∀ e, 0 < P.cap e) (a : ℕ) :
    P.queryRisk (P.improveRisk a) ≤ ENNReal.ofReal (1 / P.decisionScale ^ a) := by
  let I := P.reduced 0 hcap
  have hR := P.decisionScale_two_le
  have he := cutRisk_total (I := I) (f0 := P.start 0) (L := 1) hR a
  have hr := chosenRetries_failure_ennreal (I := I) (f0 := P.start 0) (L := 1) hR a
  have hp : 0 < P.decisionScale := zero_lt_two.trans_le hR
  rw [queryRisk, improveRisk, mul_add]
  apply (add_le_add he hr).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

-- Sketch: The search budget is at most R, and R+1 ≤ R² for R ≥ 2.
theorem locateRisk_le (hcap : ∀ e, 0 < P.cap e) (a : ℕ) :
    P.locateRisk (P.improveRisk (a + 2)) ≤ ENNReal.ofReal (1 / P.decisionScale ^ a) := by
  have hR := P.decisionScale_two_le
  have hp : 0 < P.decisionScale := zero_lt_two.trans_le hR
  have hs : ((P.searchBudget + 1 : ℕ) : ℝ) ≤ P.decisionScale ^ 2 := by
    push_cast
    nlinarith [P.searchBudget_le_scale]
  unfold locateRisk
  apply (mul_le_mul_of_nonneg_left (P.queryRisk_le hcap (a + 2)) zero_le).trans
  rw [← ENNReal.ofReal_natCast (P.searchBudget + 1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1 / P.decisionScale ^ (a + 2))).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

end BlockFlow.MaxFlow.Input
