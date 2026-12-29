import BlockFlow.MaxFlow.Online.BinaryPrice

/-!
# Online max flow with explicit fair-bit solver sampling

The method consumes separate services for opaque arithmetic, graph
hierarchies, deterministic shape parameters and single binary draws.
The bound covers the scalar fees and all solver bits, with a separate
price for each of the other two services. The success statement uses
exact arithmetic and the mathematical service model. Implementing
that model, charging structural work and compiling the whole method
remain separate from this theorem.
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

/-- Output law of the open method under the specified services. -/
noncomputable def binaryLaw (a hCost k : ℕ) :=
  ((binaryM a hCost k (Check.graph P)).interpret (model (a + 2)).serve).map (Return.result P)

-- Sketch: First identify the conditional ticket distribution of the
-- binary generator. The local bit guard succeeds on every good cut
-- sample. The two outer loops and verification are then unchanged.
theorem binaryLaw_almost {a hCost k : ℕ} (hk : refineFactor (a + 2) hCost ≤ (k : ℝ)) :
    Almost (P.binaryLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  let limit := P.normalized.binaryLimit (a + 2) k
  have hl : P.normalized.dispatchFee k (scaleBits P.normalized.decisionScale) *
      pairBits (a + 2) (scaleBits P.normalized.decisionScale) ≤ limit := by
    simp only [limit, binaryLimit, P.normalized.bitsPlan_eq _ P.normalized.capacities_eq, le_refl]
  rw [binaryLaw, P.binaryM_eq, Kernel.lower_law, P.onlineM_law, PMF.map_comp]
  refine P.represented_almost (capped hCost k) _ a
    (P.normalized.binary_local P.normalized_positive hk hl) _ (pack_valid _)
    (fun ts => evalExact (cappedM hCost k (Check.graph P) ts)) ?_
  intro ts _
  rw [cappedM, evalExact_bind, evalExact_pure]
  exact return_valid _ _

-- Sketch: Choose the numerical coefficient before receiving any
-- graph. The same representation has both the all-reply price bound
-- and the exact-service guarantee for the given error exponent.
theorem binary_flow (a hCost : ℕ) :
    ∃ k C : ℕ, ∀ P : Input,
      (∀ {V : Type} [Inhabited V] (c u : ℕ),
        (binaryM (V := V) a hCost k (Check.graph P)).Within (fee hCost c u)
          (C * (P.m + 1) * P.inputBits ^ 31 + 7480 * P.inputBits ^ 3 * (c + u))) ∧
      Almost (P.binaryLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  let k := ⌈refineFactor (a + 2) hCost⌉₊
  exact ⟨k, binaryFactor a k, fun Q =>
    ⟨fun c u => Q.binaryM_within a hCost k c u, Q.binaryLaw_almost (Nat.le_ceil _)⟩⟩

end BlockFlow.MaxFlow.Input
