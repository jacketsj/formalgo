import BlockFlow.Algo.VerifiedResidual
import BlockFlow.MaxFlow.Return.Spec

/-!
# A success law for the original-label output words

Any producer coupled on successful compact flow samples can use the
normalization and verification program. Its output specification
alone suffices, so no equality of machine internals or assumptions
on failed samples are required.
-/

namespace BlockFlow.MaxFlow.Return

open Engine Check
open scoped ENNReal

variable (P : Input)

-- Sketch: The two computations use the same bit. On success the
-- dictionary and restored array decode to the same lifted pair.
theorem run_result (y : Nat × List Nat) :
    result P (run (graph P, y)) = P.acceptFlow y := by
  rw [result, answer_eq, Input.acceptFlow_eq]
  have he : (run (graph P, y)).1 = check (graph P.normalized, proposal P y) := by
    rw [run_eq]
    rfl
  rw [he]
  rfl

/-- The observable law of decoded answers, directly from output words. -/
noncomputable def outputs {Ω : Type} (draw : PMF Ω) (out : Ω → Output) :
    PMF (Option P.MaxFlowResult) := draw.map fun s => result P (out s)

variable {Ω : Type} (draw : PMF Ω) (emit : Ω → Nat × List Nat) (out : Ω → Output)
  (hv : ∀ s ∈ draw.support, Valid (graph P, emit s) (out s))

include hv

-- Sketch: On the support, the specification identifies the raw result.
-- The resulting map then agrees with the flow-only acceptance law.
theorem outputs_eq : outputs P draw out = P.residualLaw draw emit := by
  unfold outputs Input.residualLaw
  ext y
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro s
  by_cases hs : s ∈ draw.support
  · rw [(hv s hs).1, run_result]
  · have h0 : draw s = 0 := not_ne_iff.mp hs
    simp [h0]

-- Sketch: All nonfailure outputs have been checked on the public graph.
theorem outputs_sound {o : P.MaxFlowResult} (h : some o ∈ (outputs P draw out).support) :
    P.MaxFlowSolved o := by
  rw [outputs_eq P draw emit out hv] at h
  exact P.residualLaw_sound _ _ h

-- Sketch: The same coupling transfers the model risk. No assumptions
-- are imposed on emitted flows when the compact model fails.
theorem outputs_almost (a : ℕ) (model : Ω → Option P.normalized.FlowResult)
    (hlaw : draw.map model = P.normalized.flowLaw P.normalized_positive a)
    (hagree : ∀ s ∈ draw.support, ∀ f, model s = some f → emit s = P.normalized.submit f) :
    Almost (outputs P draw out) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  rw [outputs_eq P draw emit out hv]
  exact P.residualLaw_almost a draw emit model hlaw hagree

end BlockFlow.MaxFlow.Return
