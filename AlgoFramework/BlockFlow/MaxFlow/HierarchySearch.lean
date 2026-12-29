import BlockFlow.MaxFlow.HierarchyDecision
import BlockFlow.MaxFlow.SearchRisk

/-!
# L7: integral maximum flow with an internal hierarchy

The threshold search uses a strict linear solve on the reduction
at each queried threshold. Each solve builds a cut hierarchy for
each of its own trimmed split weightings. One extra unit of the
probability exponent covers the adaptive search.
-/

namespace BlockFlow.MaxFlow.Input

open Engine
open scoped ENNReal

variable (P : Input) (hcap : ∀ e, 0 < P.cap e) (a : ℕ)

/-- Mathematical distribution on exact value and integral-flow
results, with failure represented by none. -/
noncomputable def flowLaw : PMF (Option P.FlowResult) :=
  (P.hierarchyDecision hcap (a + 1)).searchLaw

-- Sketch: Every retained witness satisfies the search invariant
-- and the stopping test rules out a better feasible value.
theorem flowLaw_sound {out : P.FlowResult} (ho : some out ∈ (P.flowLaw hcap a).support) :
    P.FlowSolved out :=
  (P.hierarchyDecision hcap (a + 1)).searchLaw_sound ho

-- Sketch: Supply the internal threshold oracle to the adaptive
-- search theorem with risk exponent a+1.
theorem flowLaw_almost :
    Almost (P.flowLaw hcap a) (fun out => ∃ sol, out = some sol ∧ P.FlowSolved sol)
      (ENNReal.ofReal (1 / P.decisionScale ^ a)) :=
  DecisionOracle.searchLaw_target P a (P.hierarchyDecision hcap (a + 1))

end BlockFlow.MaxFlow.Input
