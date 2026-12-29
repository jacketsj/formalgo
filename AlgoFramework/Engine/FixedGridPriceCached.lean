import Engine.FixedGridPrice
import Engine.FixedGridDotCache

/-! Predict a price from its exactly maintained sparse column totals.
The prediction performs no column traversal. The input totals have an
exact finite update law in `FixedGridDotCache`, and the exponent follows
the same arithmetic as the directly reduced predictor. -/

namespace Engine.FixedGrid.Price

abbrev CachedInput := Nat × Header × Dot.Totals

def cachedPrepare (x : CachedInput) : Prepared := (x.2.1,x.2.2,Dyadic.forward x.2.1.1 x.2.1.2.1)

def cachedPredict (x : CachedInput) : Parts :=
  Dyadic.inverse x.2.1.1 x.1 (predictionExponent (cachedPrepare x))

/-- Prediction from the exact cache agrees with the directly reduced
finite source. -/
theorem cachedPredict_eq (x : PredictInput) :
    cachedPredict (x.1,x.2.2,Dot.totals x.2.2.1 x.2.1) = predict x := rfl

def cachedPlan : Algorithm cachedPredict :=
  let init := (Dyadic.forwardPlan.first CachedInput).prepare
    (fun x : CachedInput => ((x.2.1.1,x.2.1.2.1),x))
  let tail := init.map (fun z =>
    (z.2.2.1.1,z.2.1,predictionExponent (z.2.2.1,z.2.2.2,z.1)))
  tail.thenDo Dyadic.inversePlan

def cachedWork (x : CachedInput) : Nat :=
  hWork x.2.1.1 x.2.1.2.1 + 2 * (x.1.log2 + 1) + 8

theorem cachedPlan_cost_le (x : CachedInput) : cachedPlan.cost x ≤ cachedWork x := by
  change 1 + Dyadic.forwardPlan.cost (x.2.1.1,x.2.1.2.1) + 1 +
    Dyadic.inversePlan.cost (x.2.1.1,x.1,predictionExponent (cachedPrepare x)) ≤ _
  rw [Dyadic.inversePlan_cost]
  have h := hWork_bound x.2.1.1 x.2.1.2.1
  change 1 + Dyadic.forwardPlan.cost (x.2.1.1,x.2.1.2.1) + 1 +
    (2 * (x.1.log2 + 1) + 6) ≤ hWork x.2.1.1 x.2.1.2.1 + 2 * (x.1.log2 + 1) + 8
  omega

theorem cachedSolves : cachedPlan.kernel.Solves (fun x y => y = cachedPredict x) cachedWork :=
  cachedPlan.correct.bound cachedPlan_cost_le

set_option maxHeartbeats 3000000 in
-- The signed exact quotient and both bounded dyadic evaluations are expanded.
build_word cachedCompiled from cachedSolves

end Engine.FixedGrid.Price
