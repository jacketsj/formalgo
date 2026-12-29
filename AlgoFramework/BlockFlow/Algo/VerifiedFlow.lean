import BlockFlow.MaxFlow.Check.Verify
import BlockFlow.MaxFlow.Check.Lift
import BlockFlow.MaxFlow.HierarchySearch

/-!
# Transferring the success bound to verified candidate outputs

D27. A candidate producer may return arbitrary words on every
failed model path. The consumer never sees the model flag. It uses
the verified acceptance bit alone to return a pair or to fail.
Agreement on successful paths is enough, without independence.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.MaxFlow.Check
open scoped ENNReal

variable (P : Input)

/-- Check in the compact representation before translating original
labels. The public input determines the graph, independently of y. -/
noncomputable def acceptCandidate (y : Candidate) : Option P.MaxFlowResult :=
  if check (graph P.normalized, y) = 1
  then some (P.liftPair (decode P.normalized y))
  else none

-- Sketch: The verifier's acceptance implies the full pair specification,
-- then the sparse lift preserves the certificate.
theorem acceptCandidate_sound (y : Candidate) {o : P.MaxFlowResult}
    (h : P.acceptCandidate y = some o) : P.MaxFlowSolved o := by
  unfold acceptCandidate at h
  split at h
  · next ha =>
    cases h
    exact P.liftPair_solved ((check_iff _ _).mp ha).2
  · cases h

/-- Produce the canonical candidate from a compact flow by residual
reachability on that same graph. -/
noncomputable def propose (f : P.normalized.FlowResult) : Candidate :=
  encode P.normalized (f.withCut P.normalized)

-- Sketch: The residual cut gives a canonical certificate. The
-- verifier accepts it, and the resulting lifted pair is optimal.
theorem accept_proposal {f : P.normalized.FlowResult} (h : P.normalized.FlowSolved f) :
    ∃ o, P.acceptCandidate (P.propose f) = some o ∧ P.MaxFlowSolved o := by
  have hs := FlowResult.withCut_solved P.normalized h
  exact ⟨_, if_pos ((check_encode _ _).mpr hs), P.liftPair_solved (by
    rw [propose, decode_encode]
    exact hs)⟩

/-- Verified outputs driven by any candidate producer over a common
probability space. No model flag is an input of this function. -/
noncomputable def verifiedLaw {Ω : Type} (draw : PMF Ω) (emit : Ω → Candidate) :
    PMF (Option P.MaxFlowResult) :=
  draw.map fun s => P.acceptCandidate (emit s)

-- Sketch: Unpack the candidate at the sampled index and use unconditional
-- soundness. This theorem has no approximation hypothesis.
theorem verifiedLaw_sound {Ω : Type} (draw : PMF Ω) (emit : Ω → Candidate)
    {o : P.MaxFlowResult} (h : some o ∈ (P.verifiedLaw draw emit).support) :
    P.MaxFlowSolved o := by
  rw [verifiedLaw, PMF.mem_support_map_iff] at h
  obtain ⟨s, _, he⟩ := h
  exact P.acceptCandidate_sound (emit s) he

-- Sketch: Pull back the model's success event to the common sample
-- space. On this event alone use agreement and certificate completeness.
-- The compact graph's decision scale dominates m+1.
theorem verifiedLaw_almost {Ω : Type} (a : ℕ) (draw : PMF Ω)
    (emit : Ω → Candidate) (model : Ω → Option P.normalized.FlowResult)
    (hlaw : draw.map model = P.normalized.flowLaw P.normalized_positive a)
    (hagree : ∀ s ∈ draw.support, ∀ f, model s = some f → emit s = P.propose f) :
    Almost (P.verifiedLaw draw emit) (fun o => ∃ out, o = some out ∧ P.MaxFlowSolved out)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  have hm := P.normalized.flowLaw_almost P.normalized_positive a
  rw [← hlaw, Almost, PMF.toOuterMeasure_map_apply] at hm
  have hp : Almost draw
      (fun s => ∃ sol, model s = some sol ∧ P.normalized.FlowSolved sol)
      (ENNReal.ofReal (1 / P.normalized.decisionScale ^ a)) := hm
  have he : ENNReal.ofReal (1 / P.normalized.decisionScale ^ a) ≤
      ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a) :=
    ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) P.normalized_scale_lower a))
  apply Almost.map
  refine (hp.monoOn ?_).trans he
  rintro s hs ⟨f, hf, hsol⟩
  rw [hagree s hs f hf]
  exact P.accept_proposal hsol

/-- Reference instance with arbitrary fallback data. A real producer
need only supply the coupling of verifiedLaw_almost. -/
noncomputable def checkedLaw (a : ℕ) (fallback : Candidate) : PMF (Option P.MaxFlowResult) :=
  P.verifiedLaw (P.normalized.flowLaw P.normalized_positive a)
    (fun o => (o.map P.propose).getD fallback)

-- Sketch: Use the law itself as the sample space and observe the identity.
theorem checkedLaw_almost (a : ℕ) (fallback : Candidate) :
    Almost (P.checkedLaw a fallback) (fun o => ∃ out, o = some out ∧ P.MaxFlowSolved out)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  unfold checkedLaw
  refine P.verifiedLaw_almost a _ _ id (PMF.map_id _) ?_
  rintro o _ f he
  change o = some f at he
  subst o
  rfl

end BlockFlow.MaxFlow.Input
