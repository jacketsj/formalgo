import BlockFlow.MaxFlow.Online.Sampling
import BlockFlow.Ipm.Driver.ShapeBits

/-!
# The binary cap is transparent on live good hierarchy replies

At the current action the static arrays yield the exact adjusted
split weights. An admissible cut family passes the binary budget
test on its shape. The new conditional step therefore has the same
success guarantee as the original numerical call.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level

-- Sketch: Rewrite the actual request as the one computed from
-- the trimmed state. Condition on the scaled hierarchy draw.
-- The scalar and binary allowances both apply on its good event.
theorem binary_local (hcap : ∀ e, 0 < P.cap e) {a hCost k limit : ℕ}
    (hk : refineFactor a hCost ≤ (k : ℝ))
    (hl : P.dispatchFee k (scaleBits P.decisionScale) *
      pairBits a (scaleBits P.decisionScale) ≤ limit) :
    P.LocalGuarantee (capped hCost k P)
      (P.onlineDraw ((model a).draw a limit)) hcap (P.improveRisk a) := by
  intro F hF b hb p r s hs
  let d := P.thresholdProblem F hF hcap
  let sz := P.reduced_graphSize_le F hF hcap
  let u := current d.context (view s) (scaleBits P.decisionScale) (r + 1)
  have hw : u.weights = splitWeights (P.reduced F hcap)
      (trimState s (d.multipliers s)).X := d.edgeWeights_eq s
  have hx := (d.inRange hs (d.multipliers_ok hs)).envelope d.data.two_le sz
  rw [← hw] at hx
  simp only [onlineDraw, Nat.succ_ne_zero, if_false, P.staticContext_eq F hF hcap b hb, hb.bits]
  change Almost ((model a).draw a limit u) _ _
  rw [draw_eq a limit u hx]
  refine (oracleLaw_almost (splitGraph u.graph) hx (a + 1)).bind ?_
  intro cs _ hc
  rw [hw] at hc
  have hbudget := P.dispatchFee_leeway F hF hcap hk
  have hbits : (observed a u cs).cost ((a + 15) * u.ell) ≤ limit :=
    (d.shape_bits_le sz hbudget hs cs hc).trans hl
  rw [if_pos hbits]
  refine (d.rawPayloads_almost a hs cs hc sz hbudget).monoOn ?_
  intro t _ ht
  erw [P.capped_eval F hF hcap hCost k b hb p r (view s) t]
  exact ht

end BlockFlow.MaxFlow.Input
