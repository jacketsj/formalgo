import BlockFlow.MaxFlow.SearchRisk
import BlockFlow.MaxFlow.MinCut

/-!
# L7: max-flow, value, and min-cut law

A certified approximate solver provider induces a decision oracle
on every queried threshold. The logarithmic adaptive search retains
its last integral flow witness, then takes its residual-reachable
source side as the minimum cut. The deterministic final extraction
does not increase the failure probability.
-/

namespace BlockFlow.MaxFlow.Input

open Engine
open scoped ENNReal

variable (P : Input)

/-- Exact max-flow output with an integral witness and minimum cut. -/
structure MaxFlowResult where
  value : ℕ
  flow : Fin P.m → ℕ
  cut : Finset (Fin P.n)

/-- Complete L7 output specification. -/
def MaxFlowSolved (out : P.MaxFlowResult) : Prop :=
  P.IsMaxFlow out.flow ∧ P.value out.flow = out.value ∧
    P.IsMinCut out.cut ∧ P.cutCapacity out.cut = out.value

/-- Extract the residual-reachable source side from the returned flow. -/
noncomputable def FlowResult.withCut (out : P.FlowResult) : P.MaxFlowResult :=
  ⟨out.value, out.flow, P.residualCut out.flow⟩

/-- The extracted cut is minimum and certifies the returned flow value. -/
-- Sketch: Apply residualCut_minCut and residualCut_value to the
-- already certified maximum flow.
theorem FlowResult.withCut_solved {out : P.FlowResult} (h : P.FlowSolved out) :
    P.MaxFlowSolved (out.withCut P) := by
  refine ⟨h.1, h.2, P.residualCut_minCut h.1, ?_⟩
  have hh := P.residualCut_value h.1
  rw [h.2] at hh
  change P.cutCapacity (P.residualCut out.flow) = out.value
  exact_mod_cast hh.symm

/-- Mathematical L7 law, parametrized by the threshold provider.
A failed search returns none. -/
noncomputable def DecisionOracle.maxFlowLaw {risk : ℝ≥0∞} (oracle : P.DecisionOracle risk) :
    PMF (Option P.MaxFlowResult) :=
  oracle.searchLaw.map (Option.map (FlowResult.withCut P))

/-- Every output on the law's support meets the complete exact
value, integral flow and min-cut specification. -/
-- Sketch: The supported output comes from a supported search return;
-- apply the search's soundness and deterministic cut extraction.
theorem DecisionOracle.maxFlowLaw_sound {risk : ℝ≥0∞} (oracle : P.DecisionOracle risk)
    {out : P.MaxFlowResult} (ho : some out ∈ (oracle.maxFlowLaw P).support) :
    P.MaxFlowSolved out := by
  rw [DecisionOracle.maxFlowLaw, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, hout⟩ := ho
  cases o with
  | none => cases hout
  | some f =>
    change some (f.withCut P) = some out at hout
    cases hout
    exact FlowResult.withCut_solved P (oracle.searchLaw_sound ho)

/-- The completed L7 law has failure risk bounded by the logarithmic
number of threshold queries times the conditional per-query risk. -/
-- Sketch: Map the good search event to its exact value/flow/cut output.
theorem DecisionOracle.maxFlowLaw_almost {risk : ℝ≥0∞} (oracle : P.DecisionOracle risk) :
    Almost (oracle.maxFlowLaw P)
      (fun out => ∃ sol, out = some sol ∧ P.MaxFlowSolved sol)
      ((P.searchBudget : ℝ≥0∞) * risk) := by
  unfold DecisionOracle.maxFlowLaw
  apply Almost.map
  refine oracle.searchLaw_almost.monoOn ?_
  intro out _ ho
  obtain ⟨f, rfl, hf⟩ := ho
  exact ⟨f.withCut P, rfl, FlowResult.withCut_solved P hf⟩

/-- The complete max-flow result has failure risk at most R⁻ᶜ
when each threshold solve uses the strengthened exponent c+1. -/
-- Sketch: Apply maxFlowLaw_almost and the uniform query-risk sum.
theorem DecisionOracle.maxFlowLaw_target (c : ℕ)
    (oracle : P.DecisionOracle (ENNReal.ofReal (1 / P.decisionScale ^ (c + 1)))) :
    Almost (oracle.maxFlowLaw P) (fun out => ∃ sol, out = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / P.decisionScale ^ c)) :=
  (oracle.maxFlowLaw_almost P).trans (P.searchBudget_risk c)

end BlockFlow.MaxFlow.Input
