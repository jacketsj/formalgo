import BlockFlow.Algo.VerifiedFlow
import BlockFlow.MaxFlow.Check.FlowValid
import BlockFlow.MaxFlow.Check.FlowCost

/-!
# Success bound for a producer emitting only value and edge flows

The concrete residual verifier generates the canonical cut on the
packed graph. No candidate cut, successful-run flag or extra random
event has to be produced by the solver.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.MaxFlow.Check
open scoped ENNReal

variable (P : Input)

/-- The compact portion of a model output needed by the machine. -/
def submit (f : P.FlowResult) : Nat × List Nat := (f.value, List.ofFn f.flow)

-- Sketch: Adjoin the canonical residual cut in the specification
-- only, then forget its bounded mark field.
theorem submit_bounded {f : P.normalized.FlowResult} (h : P.normalized.FlowSolved f) :
    FlowBounded P.normalized (P.normalized.submit f) := by
  have hb := bounded_encode _ (FlowResult.withCut_solved _ h)
  exact ⟨hb.1.1, hb.2.1, hb.2.2.1⟩

-- Sketch: Every entry of the flow array is recovered at its own
-- index, so the mark theorem computes the same cut indicator.
theorem submit_attach (f : P.normalized.FlowResult) :
    (attach (graph P.normalized, P.normalized.submit f)).2 = P.propose f := by
  have he : flow P.normalized (P.normalized.submit f) = f.flow := by
    funext e
    exact read_ofFn f.flow e 0
  have hm := canonical_marks P.normalized (P.normalized.submit f)
  rw [he] at hm
  exact congrArg (fun ms => (f.value, List.ofFn f.flow, ms)) hm

/-- Interpret the bit and mark vector from the word verifier, then
translate the accepted result back to the input labels. -/
noncomputable def acceptFlow (y : Nat × List Nat) : Option P.MaxFlowResult :=
  let r := verify (graph P.normalized, y)
  if r.1 = 1 then some (P.liftPair (decode P.normalized (y.1, y.2, r.2))) else none

-- Sketch: The computation retains exactly the generated marks.
theorem acceptFlow_eq (y : Nat × List Nat) :
    P.acceptFlow y = P.acceptCandidate (attach (graph P.normalized, y)).2 := rfl

-- Sketch: Even arbitrary data on failed paths must pass verification.
theorem acceptFlow_sound (y : Nat × List Nat) {o : P.MaxFlowResult}
    (h : P.acceptFlow y = some o) : P.MaxFlowSolved o :=
  P.acceptCandidate_sound (attach (graph P.normalized, y)).2 h

/-- A flow producer coupled to the reference law through shared draws. -/
noncomputable def residualLaw {Ω : Type} (draw : PMF Ω) (emit : Ω → Nat × List Nat) :
    PMF (Option P.MaxFlowResult) := draw.map fun s => P.acceptFlow (emit s)

-- Sketch: Apply unconditional acceptance soundness at the sampled index.
theorem residualLaw_sound {Ω : Type} (draw : PMF Ω) (emit : Ω → Nat × List Nat)
    {o : P.MaxFlowResult} (h : some o ∈ (P.residualLaw draw emit).support) :
    P.MaxFlowSolved o := by
  rw [residualLaw, PMF.mem_support_map_iff] at h
  obtain ⟨s, _, he⟩ := h
  exact P.acceptFlow_sound (emit s) he

-- Sketch: The computed marks upgrade the coupling on successful
-- outputs to the full certificates of the earlier verifier theorem.
theorem residualLaw_almost {Ω : Type} (a : ℕ) (draw : PMF Ω)
    (emit : Ω → Nat × List Nat) (model : Ω → Option P.normalized.FlowResult)
    (hlaw : draw.map model = P.normalized.flowLaw P.normalized_positive a)
    (hagree : ∀ s ∈ draw.support, ∀ f, model s = some f → emit s = P.normalized.submit f) :
    Almost (P.residualLaw draw emit) (fun o => ∃ out, o = some out ∧ P.MaxFlowSolved out)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  refine P.verifiedLaw_almost a draw
    (fun s => (attach (graph P.normalized, emit s)).2) model hlaw ?_
  intro s hs f hf
  rw [hagree s hs f hf]
  exact P.submit_attach f

end BlockFlow.MaxFlow.Input
