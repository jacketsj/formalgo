import BlockFlow.MaxFlow.Normalize
import BlockFlow.MaxFlow.HierarchySearch

/-!
# L11: mathematical law of integral maximum flow and a minimum cut

The input may have zero capacities, self-loops, isolated vertices
and multiple components. The only parameters are the input and the
desired failure exponent. The law includes the adaptive threshold
search and the internal hierarchy construction. A successful output
has an exact integral flow and a matching cut in the input graph.

This is the probability and correctness layer. A machine realization
must still account for data representation, finite precision, random
sampling and the work of all stages.
-/

namespace BlockFlow.MaxFlow.Input

open Engine
open scoped ENNReal

variable (P : Input) (a : ℕ)

/-- Run the model on the normalized graph and recover a certificate
on the original vertices and edges. -/
noncomputable def exactLaw : PMF (Option P.MaxFlowResult) :=
  (P.normalized.flowLaw P.normalized_positive a).map (Option.map P.recover)

-- Sketch: Every supported return is a recovered maximum flow.
-- The recovered flow supplies the residual minimum cut as well.
theorem exactLaw_sound {out : P.MaxFlowResult} (h : some out ∈ (P.exactLaw a).support) :
    P.MaxFlowSolved out := by
  rw [exactLaw, PMF.mem_support_map_iff] at h
  obtain ⟨o, ho, he⟩ := h
  cases o with
  | none => cases he
  | some f =>
    change some (P.recover f) = some out at he
    cases he
    exact P.recover_solved (P.normalized.flowLaw_sound P.normalized_positive a ho)

/-- With failure at most (m+1)⁻ᵃ the model returns an integral
maximum flow, its value and a minimum cut of the same capacity. -/
-- Sketch: Transfer the full search guarantee through recovery.
-- The normalized scale dominates the requested probability base.
theorem exactLaw_almost :
    Almost (P.exactLaw a) (fun o => ∃ out, o = some out ∧ P.MaxFlowSolved out)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  have h := P.normalized.flowLaw_almost P.normalized_positive a
  have he : ENNReal.ofReal (1 / P.normalized.decisionScale ^ a) ≤
      ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a) :=
    ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) P.normalized_scale_lower a))
  apply Almost.map
  refine (h.monoOn ?_).trans he
  rintro _ _ ⟨f, rfl, hf⟩
  exact ⟨P.recover f, rfl, P.recover_solved hf⟩

end BlockFlow.MaxFlow.Input
