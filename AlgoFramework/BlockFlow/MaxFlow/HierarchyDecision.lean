import BlockFlow.MaxFlow.DecisionLaw
import BlockFlow.Ipm.Driver.HierarchyDriver

/-!
# L7: a threshold decision using the rebuilt hierarchy

Use the linear singleton reduction and the strict IPM law with
its internal cut provider. All thresholds share the same input
scale, quality bound, retry count, and error exponent.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Ipm.Driver
open scoped ENNReal

variable (P : Input)

/-- Uniform parameters for the linear problem at a search threshold. -/
noncomputable def thresholdProblem (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) : LinearProblem (P.reduced F hcap) where
  f0 := P.start F
  L := 1
  ε := 1
  δ := 1 / 4
  R := P.decisionScale
  w := P.decisionWeight
  feasible := P.start_strict F hcap
  curvature := P.reduced_curvature F hcap
  connected := P.redGraph_connected
  edges := P.reduced_edges_pos F hcap
  eps_pos := zero_lt_one
  eps_le := le_rfl
  delta_pos := by norm_num
  linear := P.reduced_costGrad F hcap
  singleton := P.reduced_block_bijective F hcap
  data := P.reduced_dataBounds F hF hcap

/-- The cut hierarchy and the retry law supply both the conditional
success guarantee and the strict margin on the support. -/
noncomputable def hierarchyApprox (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (a : ℕ) :
    P.ApproxLaw F hcap (ENNReal.ofReal (1 / P.decisionScale ^ a)) :=
  let d := P.thresholdProblem F hF hcap
  let hs := P.reduced_graphSize_le F hF hcap
  ⟨d.solve hs a, d.solve_almost hs a, fun _ => d.solve_sound hs a⟩

/-- The complete mathematical decision provider, with no external
cut or IPM service required. -/
noncomputable def hierarchyDecision (hcap : ∀ e, 0 < P.cap e) (a : ℕ) :
    P.DecisionOracle (ENNReal.ofReal (1 / P.decisionScale ^ a)) :=
  DecisionOracle.ofApprox P (fun F hF => P.hierarchyApprox F hF hcap a)

end BlockFlow.MaxFlow.Input
