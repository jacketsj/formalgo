import BlockFlow.MaxFlow.Online.ServiceSpec

/-!
# Plugging independent graph and settings services into refinement

Only one graph shape and bit length arise in a normalized search.
A service may therefore have a constant-time fallback on all other
dimensions. The success analysis still conditions on the exact
weights passed by the actual trim step.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

open BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level
open scoped ENNReal

/-- Graph response contract restricted to the public driver dimensions. -/
def ProvidesCuts (a : ℕ) (serv : Kernel) : Prop :=
  ∀ r : Request ℝ, r.n = P.n → r.m = P.redEdges → r.ell = scaleBits P.decisionScale →
    Envelope r.weights (r.n + r.m) (Online.bound r.ell) (((2 : ℝ) ^ r.ell) ^ 25) →
    Almost (serv.family r) (GoodFamily a r)
      (ENNReal.ofReal (1 / ((Online.bound r.ell : ℝ) + 1) ^ (a + 1)))

-- Sketch: A service for every admissible size also handles this instance.
theorem providesCuts_of_families {a : ℕ} {serv : Kernel} (hc : FamiliesOK a serv.family) :
    P.ProvidesCuts a serv := fun r _ _ _ => hc r

-- Sketch: Rewrite the actual request as the one computed from
-- the trimmed state. Condition on the scaled hierarchy draw.
-- The scalar and binary allowances both apply on its good event.
theorem service_local (hcap : ∀ e, 0 < P.cap e) {a hCost k limit : ℕ}
    {serv : Kernel} (cf : P.ProvidesCuts a serv) (cs : SettingsOK a serv.settings)
    (hk : refineFactor a hCost ≤ (k : ℝ))
    (hl : P.dispatchFee k (scaleBits P.decisionScale) *
      pairBits a (scaleBits P.decisionScale) ≤ limit) :
    P.LocalGuarantee (capped hCost k P)
      (P.onlineDraw (serv.draw a limit)) hcap (P.improveRisk a) := by
  intro F hF b hb p r s hs
  let d := P.thresholdProblem F hF hcap
  let sz := P.reduced_graphSize_le F hF hcap
  let u := current d.context (view s) (scaleBits P.decisionScale) (r + 1)
  have hw : u.weights = splitWeights (P.reduced F hcap)
      (trimState s (d.multipliers s)).X := d.edgeWeights_eq s
  have hx := (d.inRange hs (d.multipliers_ok hs)).envelope d.data.two_le sz
  rw [← hw] at hx
  simp only [onlineDraw, Nat.succ_ne_zero, if_false, P.staticContext_eq F hF hcap b hb, hb.bits]
  change Almost (serv.draw a limit u) _ _
  rw [Kernel.draw]
  refine (cf u rfl rfl rfl hx).bind ?_
  intro y _ hy
  obtain ⟨cuts, xs, rfl, hxs, hc⟩ := hy
  rw [hw] at hc
  have hbudget := P.dispatchFee_leeway F hF hcap hk
  refine (cs P F hF hcap hCost _ limit hbudget hl p r s hs cuts xs hxs hc).monoOn ?_
  intro t _ ht
  erw [P.capped_eval F hF hcap hCost k b hb p r (view s) t]
  exact ht

end BlockFlow.MaxFlow.Input
