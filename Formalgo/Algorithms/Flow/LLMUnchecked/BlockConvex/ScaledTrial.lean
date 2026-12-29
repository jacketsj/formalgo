import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Application
import BlockFlow.Applications.Scaling.Piecewise.Flow
import BlockFlow.Applications.Scaling.Search.Work

set_option linter.all false

/-! # High powers with a purely relative error target

Each scale uses the tangent continuation of t^p above one. This
keeps the starting cost linear in the scaled inputs and preserves
the curvature bound of the original powers.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Engine Gen

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}

structure PowerInput (N : Network n m) (F : BaseFamily P) (p : ℕ) (L ε : ℝ) where
  start : Fin m → ℝ
  interior : N.Interior start
  relative : 0 < ε ∧ ε ≤ 1
  exponent : 1 ≤ p
  curvature : 1 ≤ L
  powered : ∀ B, Curvature.CurvatureBound L (fun z => F.value B z ^ p)

namespace PowerInput

variable (x : PowerInput N F p L ε)

theorem valid {r : ℝ} (hr : 0 < r) :
    Valid (F.problem N p r hr) x.start L (ε / 2) (ε / 16) :=
  ⟨x.interior, F.smoothCosts N hr x.exponent x.curvature x.powered,
    ⟨by linarith [x.relative.1], by linarith [x.relative.2]⟩, by linarith [x.relative.1]⟩

/-- Use the certificate for a single positive scale, including the
fallback on a failed solve. -/
theorem query_of_flowLaw (a : ℕ) (r : ℝ) (hr : 0 < r)
    (μ : PMF (Option (Fin m → ℝ))) (law : FlowLaw (F.problem N p r hr) (ε / 2) (ε / 16) a μ) :
    Almost (μ.map (fun out => out.getD x.start)) (Search.Good N.Feasible (F.loads N) p ε r)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
  apply Almost.map
  have hn : Almost μ (fun o => o ≠ none)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
    unfold Almost
    have hf := law.failure
    rw [← PMF.toOuterMeasure_apply_singleton] at hf
    refine le_trans (μ.toOuterMeasure.mono ?_) hf
    intro o ho
    exact not_not.mp ho
  apply hn.monoOn
  intro out ho h
  cases out with
  | none => exact (h rfl).elim
  | some f =>
    obtain ⟨_,hc⟩ := law.certified ho
    exact F.certified_good N hr x.exponent x.curvature x.powered x.relative.1.le hc

/-- Fall back to the supplied flow on a failed call. The probability
proof charges such a call as a failure even if it gave a good answer. -/
noncomputable def query (a : ℕ) (r : ℝ) : PMF (Fin m → ℝ) :=
  if hr : 0 < r then (flows (x.valid hr) a).map (fun out => out.getD x.start)
  else PMF.pure x.start

-- Sketch: The certificate controls exactly the clipped trial objective.
theorem query_almost (a : ℕ) (r : ℝ) (hr : 0 < r) :
    Almost (x.query a r) (Search.Good N.Feasible (F.loads N) p ε r)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
  unfold query
  rw [dif_pos hr]
  exact x.query_of_flowLaw a r hr _ (projectedFlowLaw (x.valid hr) a)

end PowerInput
end Formalgo.Algorithms.BlockConvexFlow
