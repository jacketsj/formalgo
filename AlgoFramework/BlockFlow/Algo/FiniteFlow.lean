import BlockFlow.Impl.Finite.OuterDigits
import BlockFlow.Impl.Finite.OuterSearch
import BlockFlow.Algo.RepresentedFlow

/-!
# Exact integral maximum flow using only individual fair bits

All internal numerical computations are finite. The implementation
starts at the raw graph words and runs the original verifier on the
returned proposal. The internal search meter is preserved unchanged.
Its charge omits packing and verification. No work estimate is
required for either of the two correctness theorems.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open scoped ENNReal

/-- A family of finite callbacks. This allows early size checks
and alternative schedules to reuse the public driver. -/
abbrev ProviderFamily := ∀ Q : Input, ℕ → Q.FiniteProvider FiniteRandomRet

def ProviderFamily.Reliable (provider : ProviderFamily) : Prop :=
  ∀ Q : Input, ∀ h : ∀ e, 0 < Q.cap e, ∀ a : ℕ,
    FiniteProvider.Correct Q h a 240 (provider Q a) finiteRandomProvide (Q.providerRisk a)

variable (P : Input) (provider : ProviderFamily)

/-- The compact search uses exponent 240 for the outer grid and
reserves two powers of the decision scale for adaptive calls. -/
def finiteCore (a : ℕ) : Method DigitRet (FiniteMeter (Option (Proposal P.m))) :=
  (P.finiteSearch P.endpoints P.capacities 240 (provider P (a+2))).link drawRandom

-- Sketch: Replace all bit blocks by the joint law of the two independent
-- interfaces. Sum conditional errors across stages and midpoints.
theorem finiteCore_almost (hp : provider.Reliable) (hcap : ∀ e, 0 < P.cap e) (a : ℕ) :
    Almost ((P.finiteCore provider a).interpret digitProvide) (fun z => P.Located z.value)
      (ENNReal.ofReal (1 / P.decisionScale ^ a)) := by
  rw [finiteCore, drawRandom_law]
  have h := P.finiteSearch_almost hcap (a+2) 240 _ _ P.endpoints_eq P.capacities_eq
    le_rfl _ _ (hp P hcap (a+2))
  refine h.trans ?_
  simpa only [locateRisk, queryRisk, Nat.cast_add, Nat.cast_one] using! P.locateRisk_le hcap a

/-- Always check the proposal on the original graph. -/
def finiteFlowM (a : ℕ) (g : Check.Graph) : Method DigitRet (FiniteMeter Return.Output) :=
  match readGraph (Pack.pack g).1 with
  | none => pure ⟨Return.run (g,(0,[])), FiniteWork.zero⟩
  | some Q => (fun z => z.map (fun y => Return.run (g,Q.sendFlow y))) <$> Q.finiteCore provider a

-- Sketch: The canonical normalization output decodes to the
-- compact positive-capacity input, including on empty graphs.
theorem finiteFlowM_graph (a : ℕ) :
    finiteFlowM provider a (Check.graph P) =
      (fun z => z.map (fun y => Return.run (Check.graph P,P.normalized.sendFlow y))) <$>
        P.normalized.finiteCore provider a := by
  rw [finiteFlowM, P.readGraph_pack _ (pack_valid _)]

-- Sketch: The residual check is independent of every random reply.
theorem finiteFlowM_sound (a : ℕ) :
    (finiteFlowM provider a (Check.graph P)).Ensures fun z =>
      ∀ o, Return.result P z.value = some o → P.MaxFlowSolved o := by
  rw [finiteFlowM_graph, Method.ensures_map]
  apply Method.any_reply
  intro z o ho
  change Return.result P (Return.run (Check.graph P, P.normalized.sendFlow z.value)) = some o at ho
  rw [Return.run_result] at ho
  exact P.acceptFlow_sound _ ho

/-- Decode the original-label solution after removing the work fields. -/
noncomputable def finiteFlowLaw (a : ℕ) :=
  ((finiteFlowM provider a (Check.graph P)).interpret digitProvide).map
    (fun z => Return.result P z.value)

-- Sketch: A located solution on the compact input is accepted by
-- the public checker. Its failure bound already accounts for all
-- adaptive retries and dominates the required original-edge scale.
theorem finiteFlowLaw_almost (hp : provider.Reliable) (a : ℕ) :
    Almost (P.finiteFlowLaw provider a) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  rw [finiteFlowLaw, finiteFlowM_graph, Method.interpret_pmf_map]
  apply Almost.map
  apply Almost.map
  have h := P.normalized.finiteCore_almost provider hp P.normalized_positive a
  apply Almost.monoOn (h.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ (by positivity) P.normalized_scale_lower a))))
  intro z _ hz
  change ∃ sol, Return.result P (Return.run (Check.graph P, P.normalized.sendFlow z.value)) =
    some sol ∧ P.MaxFlowSolved sol
  rw [Return.run_result]
  exact P.accept_located hz

end BlockFlow.MaxFlow.Input
