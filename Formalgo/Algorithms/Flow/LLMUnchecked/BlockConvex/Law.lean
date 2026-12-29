import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Spec

set_option linter.all false

/-! # Randomized block-convex flow

These results concern the output law. They do not assert a RAM running time.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

/-- Every returned flow is strictly feasible. Its price certificate
gives the approximation guarantee against the optimum. The probability
of returning no result is at most one over the input scale to power a. -/
theorem blockConvexFlow (h : Valid I f₀ L ε δ) (a : ℕ) :
    solve h a none ≤ ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
    ∀ out, some out ∈ (solve h a).support →
      I.StrictlyFeasible out.flow ∧
      I.objective out.flow ≤ (1 + ε) * I.lowerBound out.flow out.price + δ ∧
      I.lowerBound out.flow out.price ≤ I.OPT ∧
      I.objective out.flow ≤ (1 + ε) * I.OPT + δ := by
  refine ⟨solve_none h a, ?_⟩
  intro out ho
  have hc : I.Certified ε δ out.flow out.price := solve_certified h a ho
  obtain ⟨_, _, hopt⟩ := hc.sound h.smooth h.relative.1.le
  have hd := Ipm.Certificate.dual_le_OPT I out.price ⟨_, h.start.feasible⟩
  exact ⟨hc.1, hc.2, (BlockInstance.lowerBound_le_dual h.smooth hc.1 out.price).trans hd, hopt⟩

end Formalgo.Algorithms.BlockConvexFlow
