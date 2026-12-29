import BlockFlow.MaxFlow.Online.Price

/-!
# Max flow with live online sampling

A single open method computes an integral maximum flow and a
matching minimum cut. It asks for scalar arithmetic and fresh
samples on explicit weighted graphs. The law below uses exact
scalar replies and the mathematical hierarchy and trial sampler.
The two service charges are separated from structural costs and
from the outstanding compilation and precision obligations.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open scoped ENNReal

/-- Evaluate the online method under the model service, returning the
decoded original-label answer. Use two extra powers in all local calls. -/
noncomputable def onlineLaw (a hCost k : ℕ) :=
  ((onlineM hCost k (Check.graph P)).interpret (provide (sample (a + 2)))).map (Return.result P)

-- Sketch: Transfer the public replay theorem through equality of
-- output laws. Use the unfiltered sampler bound at live cursors.
theorem onlineLaw_almost {a hCost k : ℕ} (hk : refineFactor (a + 2) hCost ≤ (k : ℝ)) :
    Almost (P.onlineLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  rw [onlineLaw, P.onlineM_law, PMF.map_comp]
  refine P.represented_almost (capped hCost k) _ a
    (P.normalized.online_local P.normalized_positive hk) _ (pack_valid _)
    (fun ts => evalExact (cappedM hCost k (Check.graph P) ts)) ?_
  intro ts _
  rw [cappedM, evalExact_bind, evalExact_pure]
  exact return_valid _ _

-- Sketch: A universal integer coefficient suffices before seeing
-- the graph. The cost estimate holds for any external per-call price.
theorem online_flow (a hCost : ℕ) :
    ∃ k C : ℕ, ∀ P : Input,
      (∀ {V : Type} [Inhabited V] (c : ℕ),
        (onlineM (V := V) hCost k (Check.graph P)).Within (price hCost c)
          (C * (P.m + 1) * P.inputBits ^ 30 + 7480 * P.inputBits ^ 3 * c)) ∧
      Almost (P.onlineLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  let k := ⌈refineFactor (a + 2) hCost⌉₊
  exact ⟨k, 30000 * (k + 8000), fun Q =>
    ⟨fun c => Q.onlineM_within hCost k c, Q.onlineLaw_almost (Nat.le_ceil _)⟩⟩

end BlockFlow.MaxFlow.Input
