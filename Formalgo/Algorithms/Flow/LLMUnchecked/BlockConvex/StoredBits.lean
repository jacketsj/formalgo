import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredReplay
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredCircuit
import BlockFlow.Applications.Circuit.Local.RawPrograms

set_option linter.all false

/-! # Fair-bit guarantees for stored trials

The graph hierarchy and all retries share a single list of bits.
The cursor counts the consumed prefix. The tape bound is independent
of the returned answer. These are bit and correctness guarantees.
-/

namespace Formalgo.Algorithms.BlockConvexFlow
open BlockFlow BlockFlow.Applications BlockFlow.Ipm.Driver

namespace StoredTape
variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (h : Valid I f₀ L ε δ) (a : ℕ)

/-- Shared replay guarantee with the dual inequality and a direct
comparison to any feasible flow. -/
theorem guarantee (p : Sources h a) :
    let run := run h a p
    let r := bitBudget h a
    (fairBits r).toOuterMeasure {bits | (run bits).1 = none} ≤
      ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
    ∀ bits, (run bits).2 ≤ r ∧ ∀ o, (run bits).1 = some o →
      I.StrictlyFeasible o.flow ∧
      I.objective o.flow ≤ (1 + ε) * Ipm.Certificate.dual I o.price + δ ∧
      ∀ f, I.Feasible f → I.objective o.flow ≤ (1 + ε) * I.objective f + δ := by
  have H := transfer h a p
  refine ⟨H.1,fun bits => ⟨(H.2 bits).1,?_⟩⟩
  intro out ho
  have hc := (H.2 bits).2 out ho
  have hs := hc.sound h.smooth h.relative.1.le
  refine ⟨hc.1,hs.2.1,?_⟩
  intro f hf
  exact hs.2.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (I.OPT_le (f:=f) hf) (by linarith [h.relative.1])) le_rfl)

end StoredTape

/-- One stored solver for all valid block costs with exact derivative access. -/
theorem storedBlockConvexFlowWithBits {I : BlockInstance} {f₀ : Fin I.m → ℝ}
    {L ε δ : ℝ} (h : Valid I f₀ L ε δ) (a : ℕ) :
    let run := StoredTape.run h a (StoredTape.oracle h a)
    let r := bitBudget h a
    (fairBits r).toOuterMeasure {bits | (run bits).1 = none} ≤
      ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
    ∀ bits, (run bits).2 ≤ r ∧ ∀ o, (run bits).1 = some o →
      I.StrictlyFeasible o.flow ∧
      I.objective o.flow ≤ (1 + ε) * Ipm.Certificate.dual I o.price + δ ∧
      ∀ f, I.Feasible f → I.objective o.flow ≤ (1 + ε) * I.objective f + δ :=
  StoredTape.guarantee h a (StoredTape.oracle h a)

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B)

noncomputable def StoredCircuit.sources (a : ℕ) : StoredTape.Sources (validCircuits x C) a :=
  fun hm =>
    ⟨StoredCircuit.family x C hm a, Circuit.Local.Stored.RawCall.programs P (StoredCircuit.joined x) C
      (Circuit.Local.prepareCircuits P.block C).value ((validCircuits x C).problem hm) a⟩

/-- Circuit responses and residual checks with the same tape budget. -/
theorem storedCircuitFlowWithBits (a : ℕ) :
    let I := Circuit.problem P N C
    let L := 2 * (Circuit.maxDegree C : ℝ)
    let h := validCircuits x C
    let run := StoredTape.run h a (StoredCircuit.sources x C a)
    let r := bitBudget h a
    (fairBits r).toOuterMeasure {bits | (run bits).1 = none} ≤
      ENNReal.ofReal (1 / max 2 (I.R x.start L ε δ) ^ a) ∧
    ∀ bits, (run bits).2 ≤ r ∧ ∀ o, (run bits).1 = some o →
      N.Interior o.flow ∧
      (∑ B, (C B).circuit.cost (P.load N o.flow)) ≤
        (1 + ε) * Ipm.Certificate.dual I o.price + δ ∧
      ∀ f, N.Feasible f → I.objective o.flow ≤ (1 + ε) * I.objective f + δ :=
  StoredTape.guarantee (validCircuits x C) a (StoredCircuit.sources x C a)

end Formalgo.Algorithms.BlockConvexFlow
