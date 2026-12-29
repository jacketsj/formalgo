import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Application
import BlockFlow.Applications.Circuit.DegreeBound

set_option linter.all false

/-! # Block costs given by shared arithmetic circuits -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B)

theorem validCircuits :
    Valid (Circuit.problem P N C) x.start (2 * (Circuit.maxDegree C : ℝ)) ε δ :=
  ⟨x.interior, Circuit.smooth C N, x.relative, x.additive⟩

/-- Each circuit is safe at zero, reads only its own block and defines
a convex cost. The curvature bound follows from the formal degrees. -/
theorem circuitCosts (a : ℕ) :
    Optimizes N (fun f => ∑ B, (C B).circuit.cost (P.load N f)) ε δ a
      (flows (validCircuits x C) a) := by
  have h := validCircuits x C
  refine ⟨failure_le h a, ?_⟩
  intro f hf
  obtain ⟨_,hc⟩ := flows_certified h a hf
  refine ⟨hc.1, ?_⟩
  intro g hg
  have hopt := (hc.sound h.smooth x.relative.1.le).2.2
  have hle := (Circuit.problem P N C).OPT_le (f := g) hg
  exact hopt.trans (add_le_add
    (mul_le_mul_of_nonneg_left hle (by linarith [x.relative.1])) le_rfl)

/-- Circuit specialization with a single accuracy parameter and
vertex prices as in Theorem 8.1. -/
theorem circuitFlow (y : Request N ε (ε / 2)) (a : ℕ) :
    let I := Circuit.problem P N C
    let trial := solve (validCircuits y C) a
    trial none ≤ ENNReal.ofReal (1 / max 2 (I.R y.start (2 * (Circuit.maxDegree C : ℝ))
      ε (ε / 2)) ^ a) ∧
    ∀ out, some out ∈ trial.support →
      N.Interior out.flow ∧
      ∑ B, (C B).circuit.cost (P.load N out.flow) ≤
        (1 + ε) * Ipm.Certificate.dual I out.price + ε := by
  have h := validCircuits y C
  refine ⟨(blockConvexFlow h a).1, ?_⟩
  intro out ho
  have hc : (Circuit.problem P N C).Certified ε (ε / 2) out.flow out.price :=
    solve_certified h a ho
  have hd := (hc.sound h.smooth h.relative.1.le).2.1
  exact ⟨hc.1, hd.trans (add_le_add le_rfl (by linarith [y.relative.1]))⟩

end Formalgo.Algorithms.BlockConvexFlow
