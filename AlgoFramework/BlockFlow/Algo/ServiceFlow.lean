import BlockFlow.Algo.GatedFlow
import BlockFlow.MaxFlow.Online.ServiceLaw

/-!
# Gated flow under independent service contracts

Only good rows need to yield successful numerical controls. All
other outcomes have already been charged to the hierarchy's risk.
The proof uses the public dimensions of the packed input when
checking applicability of the graph provider.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

open scoped ENNReal

-- Sketch: Remove the return gate after decoding. The represented
-- loop theorem only needs the conditional one-step guarantee, so
-- the two service implementations may change independently.
theorem service_flow {s : Stages} (hs : s.Valid) {a hCost k : ℕ}
    (hk : refineFactor (a + 2) hCost ≤ (k : ℝ))
    {serv : Kernel} (cf : P.normalized.ProvidesCuts (a + 2) serv)
    (cs : SettingsOK (a + 2) serv.settings) :
    Almost (((gatedM s a hCost k (Check.graph P)).interpret serv.serve).map (Return.result P))
      (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  let limit := P.normalized.binaryLimit (a + 2) k
  have hl : P.normalized.dispatchFee k (scaleBits P.normalized.decisionScale) *
      pairBits (a + 2) (scaleBits P.normalized.decisionScale) ≤ limit := by
    simp only [limit, binaryLimit, P.normalized.bitsPlan_eq _ P.normalized.capacities_eq, le_refl]
  rw [P.gatedLaw_eq hs, P.binaryM_eq, Kernel.lower_law, P.onlineM_law, PMF.map_comp]
  refine P.represented_almost (capped hCost k) _ a
    (P.normalized.service_local P.normalized_positive cf cs hk hl) _ (pack_valid _)
    (fun ts => evalExact (cappedM hCost k (Check.graph P) ts)) ?_
  intro ts _
  rw [cappedM, evalExact_bind, evalExact_pure]
  exact return_valid _ _

end BlockFlow.MaxFlow.Input
