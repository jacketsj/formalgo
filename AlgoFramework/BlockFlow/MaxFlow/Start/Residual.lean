import BlockFlow.MaxFlow.GridExactDataPlan
import BlockFlow.Gen.ForestRoute.Residual

/-!
# A single scan for the starting imbalance

All starting flows are half-integral. At denominator two, the
residual of the original capacity vector against zero demand is
the negative doubled imbalance at every vertex.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

/-- Store negative doubled imbalances, so source-star requirements
can be read using the positive part. -/
def initialResidual (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) :
    Charged (Vector ℤ P.n) :=
  (Charged.pay (P.m + P.n) (cap.map Int.ofNat, Vector.replicate P.n (0 : ℤ))).thenDo
    (fun d => residualPlan orig d.1 d.2)

-- Sketch: Count initialization and reuse the residual incidence scan.
theorem initialResidual_cost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) :
    (P.initialResidual orig cap).cost = P.m + P.n + 10 * P.m := by
  simp [initialResidual, residualPlan_cost]

-- Sketch: The doubled half-capacity scan is the original integer
-- incidence sum. The head and tail contributions cancel on loops.
theorem initialResidual_entry (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap) (v : Fin P.n) :
    (↑(vectorFn (P.initialResidual orig cap).value v) : ℝ) = -(2 * P.imb v) := by
  have hmap : vectorFn (cap.map Int.ofNat) = fun e => (P.cap e : ℤ) := by
    rw [← hc]
    funext i
    simp [vectorFn]
  have hz : vectorFn (Vector.replicate P.n (0 : ℤ)) v = 0 := by simp [vectorFn]
  simp only [initialResidual, Charged.thenDo_value, Charged.pay_value, residualPlan_value,
    hmap, hz, ho, zero_sub, Int.cast_neg, neg_inj, imb, Digraph.inflow, Finset.mul_sum,
    Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> push_cast <;> ring

end BlockFlow.MaxFlow.Input
