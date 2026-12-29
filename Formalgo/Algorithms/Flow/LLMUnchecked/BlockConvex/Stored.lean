import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Restore
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Exact

set_option linter.all false

/-! # General block flow with stored integer trials

The sampler, price corrections, primal updates and final residual
test use the same integer trial state. The surrounding driver,
derivative oracle and local search use mathematical arithmetic.
This result gives the output law and certificate on the input graph.
-/
namespace Formalgo.Algorithms.BlockConvexFlow
open BlockFlow BlockFlow.Ipm.Nonlinear.Words.Runtime

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
  (h : Valid I f₀ L ε δ) (a : ℕ)

namespace Stored

noncomputable def family (hm : 1 ≤ I.m) :=
  Exact.family (h.problem hm) (L := L) h.smooth a

noncomputable def solve :=
  Restored.solve h a (fun hm => (family h a hm).solver)

theorem failure :
    solve h a none ≤ ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) :=
  Restored.failure h a (fun hm => (family h a hm).solver)

theorem certified {out} (ho : some out ∈ (solve h a).support) :
    I.Certified ε δ out.flow out.price :=
  Restored.certified h a (fun hm => (family h a hm).solver) ho

end Stored

/-- Every returned flow is strictly feasible. The price bound
certifies its objective against all feasible competitors. -/
theorem storedBlockConvexFlow :
    let trial := Stored.solve h a
    trial none ≤ ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
    ∀ out, some out ∈ trial.support →
      I.StrictlyFeasible out.flow ∧
      I.objective out.flow ≤ (1 + ε) * I.lowerBound out.flow out.price + δ ∧
      I.lowerBound out.flow out.price ≤ I.OPT ∧
      ∀ f, I.Feasible f → I.objective out.flow ≤ (1 + ε) * I.objective f + δ := by
  refine ⟨Stored.failure h a,?_⟩
  intro out ho
  have hc := Stored.certified h a ho
  have hd := Ipm.Certificate.dual_le_OPT I out.price ⟨_, h.start.feasible⟩
  refine ⟨hc.1,hc.2,(BlockInstance.lowerBound_le_dual h.smooth hc.1 out.price).trans hd,?_⟩
  intro f hf
  exact (hc.sound h.smooth h.relative.1.le).2.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (I.OPT_le (f:=f) hf) (by linarith [h.relative.1])) le_rfl)

end Formalgo.Algorithms.BlockConvexFlow
