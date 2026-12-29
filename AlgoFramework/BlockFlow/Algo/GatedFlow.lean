import BlockFlow.MaxFlow.Bridge.Gated

/-!
# Maximum flow with checked boundaries on all three machine calls

The public driver uses serialized graph words, adaptive legal
thresholds and a guard before dispatching to the return machine.
`Stages.Realized`, `Input.seed_bills` and `Return.gated_word`
give the entry-point programs and their bounds. The remaining
method asks for scalars, hierarchy data, numerical parameters and
fair bits. Its request bill and exact-service success are separate
from the machine costs.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

open scoped ENNReal

/-- Distribution of decoded public answers with the guarded return. -/
noncomputable def gatedLaw (s : Stages) (a hCost k : ℕ) :=
  ((gatedM s a hCost k (Check.graph P)).interpret (model (a + 2)).serve).map
    (Return.result P)

-- Sketch: Interpret the two equal methods after decoding. This works
-- with any service, even one giving inaccurate numerical replies.
theorem gatedLaw_eq {V : Type} [Inhabited V] {s : Stages} (hs : s.Valid) (a hCost k : ℕ)
    (serve : ∀ q, PMF (Sampling.Answer V q)) :
    ((gatedM s a hCost k (Check.graph P)).interpret serve).map (Return.result P) =
      ((binaryM a hCost k (Check.graph P)).interpret serve).map (Return.result P) := by
  rw [← Method.interpret_pmf_map, ← Method.interpret_pmf_map, P.gatedM_result a hCost k hs]

-- Sketch: Choose the programs and the scalar guard constants once.
-- Pathwise soundness uses only verifier correctness. Apply the exact
-- service law to the decoded identity for the probability estimate.
theorem gated_flow :
    ∃ s : Stages, s.Realized ∧ s.Valid ∧ ∀ a hCost : ℕ,
      ∃ k C : ℕ, ∀ P : Input,
        (∀ {V : Type} [Inhabited V],
          (gatedM (V := V) s a hCost k (Check.graph P)).Ensures fun y =>
            ∀ o, Return.result P y = some o → P.MaxFlowSolved o) ∧
        (∀ {V : Type} [Inhabited V] (c u : ℕ),
          (gatedM (V := V) s a hCost k (Check.graph P)).Within (fee hCost c u)
            (C * (P.m + 1) * P.inputBits ^ 31 + 7480 * P.inputBits ^ 3 * (c + u))) ∧
        Almost (P.gatedLaw s a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
          (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  refine ⟨stages, stages_realized, stages_valid, ?_⟩
  intro a hCost
  let k := ⌈refineFactor (a + 2) hCost⌉₊
  refine ⟨k, binaryFactor a k, ?_⟩
  intro P
  refine ⟨P.gatedM_sound a hCost k stages_valid, P.gatedM_within a hCost k stages_valid, ?_⟩
  rw [gatedLaw, P.gatedLaw_eq stages_valid]
  exact P.binaryLaw_almost (Nat.le_ceil _)

end BlockFlow.MaxFlow.Input
