import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Restore
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Circuits
import BlockFlow.Applications.Circuit.Local.Stored

set_option linter.all false

/-! # Circuit flow with integer trial state

Each nonlinear call runs the stored sampler, sparse updates, residual
test and retries. The surrounding graph and stage operations, and the
arithmetic that produces the local answers, still use mathematical
observations. The theorem concerns the output law.
-/
namespace Formalgo.Algorithms.BlockConvexFlow
open BlockFlow BlockFlow.Applications
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B)

namespace StoredCircuit

noncomputable def joined : Network (Fintype.card N.graph.Hub) m :=
  ⟨N.graph.joined,N.lower,N.upper,N.graph.joined.inflow x.start,N.nonneg,N.room⟩

noncomputable def family (hm : 1 ≤ m) (a : ℕ) :=
  Circuit.Local.Stored.family P (joined x) C (Circuit.Local.prepareCircuits P.block C).value
    ((validCircuits x C).problem hm) a

noncomputable def solve (a : ℕ) : PMF (Option (ExitResult (Circuit.problem P N C))) :=
  Restored.solve (validCircuits x C) a (fun hm => (family x C hm a).solver)

theorem failure (a : ℕ) :
    solve x C a none ≤ ENNReal.ofReal
      (1 / max 2 ((Circuit.problem P N C).R x.start (2*(Circuit.maxDegree C : ℝ)) ε δ) ^ a) :=
  Restored.failure (validCircuits x C) a (fun hm => (family x C hm a).solver)

theorem certified (a : ℕ) {out} (ho : some out ∈ (solve x C a).support) :
    (Circuit.problem P N C).Certified ε δ out.flow out.price :=
  Restored.certified (validCircuits x C) a (fun hm => (family x C hm a).solver) ho

end StoredCircuit

/-- Except for a bounded probability of failure, the stored trial
solver returns an interior flow and vertex prices. Every output
satisfies the dual inequality and competes with every feasible flow. -/
theorem storedCircuitFlow (a : ℕ) :
    let I := Circuit.problem P N C
    let L := 2 * (Circuit.maxDegree C : ℝ)
    let trial := StoredCircuit.solve x C a
    trial none ≤ ENNReal.ofReal (1 / max 2 (I.R x.start L ε δ) ^ a) ∧
    ∀ out, some out ∈ trial.support →
      N.Interior out.flow ∧
      (∑ B, (C B).circuit.cost (P.load N out.flow)) ≤
        (1 + ε) * Ipm.Certificate.dual I out.price + δ ∧
      ∀ f, N.Feasible f → I.objective out.flow ≤ (1 + ε) * I.objective f + δ := by
  intro I L trial
  refine ⟨StoredCircuit.failure x C a,?_⟩
  intro out ho
  have hc := StoredCircuit.certified x C a ho
  have hs := hc.sound (validCircuits x C).smooth x.relative.1.le
  refine ⟨hc.1,hs.2.1,?_⟩
  intro f hf
  exact hs.2.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (I.OPT_le (f:=f) hf) (by linarith [x.relative.1])) le_rfl)

end Formalgo.Algorithms.BlockConvexFlow
