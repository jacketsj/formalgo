import BlockFlow.MaxFlow.Locate.Method
import BlockFlow.MaxFlow.Locate.Cache
import BlockFlow.MaxFlow.Driver.Work

/-!
# Uniform scalar allowance for adaptive threshold search

The initial sum and the capacity maximum have separate charges.
The search does not need a successful-path assumption to bound
the number of scalar operations. Even on arbitrary replies the
interval update keeps every attempted threshold within the initial
sum, but the ticket list can also be capped independently.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen

variable {V T : Type} [Inhabited V] (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (u : ℕ → P.Improver V T)

/-- A uniform implementation-side bound, including malformed tickets. -/
def Priced (hCost refine : ℕ) := ∀ F a, Setup.Rep P F a →
  ∀ p r f t, (u F a p r f t).Within (opFee hCost) refine

-- Sketch: At most one threshold call for any interval.
theorem locateStep_within (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {hCost refine : ℕ} (hu : P.Priced u hCost refine) (s : Cache P.m) (ts : List T) :
    (P.locateStep orig cap u s ts).Within (opFee hCost)
      (P.thresholdFee (scaleBits P.decisionScale) refine) := by
  unfold locateStep
  split
  · exact (P.thresholdM_within orig cap s.mid (u s.mid) ho hc (hu s.mid) ts).bind
      (m := 0) fun _ => Method.within_pure _ _
  · exact Method.within_pure _ _

-- Sketch: Apply the open-method tape bound to the capped outer list.
theorem locateM_within (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {hCost refine : ℕ} (hu : P.Priced u hCost refine) (ts : List (List T)) :
    (P.locateM orig cap u ts).Within (opFee hCost)
      ((P.searchBudget + 1) * P.thresholdFee (scaleBits P.decisionScale) refine) := by
  simp only [locateM, P.searchInit_value cap hc]
  exact (StopTape.within (P.locateStep_within orig cap u ho hc hu) none _ _).mono
    (Nat.mul_le_mul_right _ (List.length_take_le _ _))

-- Sketch: One sum, one logarithm and one zero vector.
theorem searchInit_cost (hc : vectorFn cap = P.cap) :
    (P.searchInit cap).cost = 4 * P.m + 2 * P.capSum.log2 + 8 := by
  simp only [searchInit, Charged.thenDo_cost, Charged.pay_cost, capSumPlan_cost,
    P.capSumPlan_value cap hc, Engine.Library.log2]
  omega

end BlockFlow.MaxFlow.Input
