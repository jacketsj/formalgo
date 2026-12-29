import BlockFlow.Algo.HierarchyFlow
import BlockFlow.Impl.Settings.Service

/-!
# Integral maximum flow from scalar operations and independent bits

The method consumes serialized graph words. It computes the hierarchy,
deterministic controls, adaptive thresholds and trial tapes itself.
Scalar elements remain opaque. The theorem counts all bit and scalar
questions along every path, including unsuccessful attempts. The
success probability uses the exact scalar interpretation. Structural
work, scalar implementation and a single whole-program word-RAM bound
remain separate obligations.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

open BlockFlow.Impl.Services
open scoped ENNReal

/-- The only external questions are scalar primitives and individual bits. -/
def scalarM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    Method (Services.Reply V) Return.Output :=
  hierarchyM (Settings.settingsM (a + 2)) a hCost k g

/-- Exact interpretation with independent fair binary draws. -/
noncomputable def scalarLaw (a hCost k : ℕ) :=
  ((scalarM a hCost k (Check.graph P)).interpret Services.exactService).map (Return.result P)

-- Sketch: Pathwise soundness of the return gate holds for every
-- installed set of services and every sequence of scalar replies.
theorem scalarM_sound {V : Type} [Inhabited V] (a hCost k : ℕ) :
    (scalarM (V := V) a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o :=
  P.hierarchyM_sound _ _ _ _

-- Sketch: Integer fraction loads produce the numerical settings
-- proved valid for every possible order of the sampled rows.
theorem scalarLaw_almost {a hCost k : ℕ}
    (hk : refineFactor (a + 2) hCost ≤ (k : ℝ)) :
    Almost (P.scalarLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  apply P.hierarchyM_almost (f := Settings.settingsM (a + 2)) hk
  simp only [Settings.settingsM_eval]
  exact Settings.modelOptions_ok _

-- Sketch: Take a single numerical allowance before receiving the
-- graph. The twelve scalar questions for controls have a constant
-- fee for every shape. Combine the uniform bound with the verified
-- conditional law and the independent pathwise verifier.
theorem scalar_flow (a hCost : ℕ) :
    ∃ k C d : ℕ, ∀ P : Input,
      (∀ {V : Type} [Inhabited V],
        (scalarM (V := V) a hCost k (Check.graph P)).Ensures fun y =>
          ∀ o, Return.result P y = some o → P.MaxFlowSolved o) ∧
      (∀ {V : Type} [Inhabited V],
        (scalarM (V := V) a hCost k (Check.graph P)).Within (Services.fee hCost)
          (C * (P.m + 1) * P.inputBits ^ d)) ∧
      Almost (P.scalarLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  let k := ⌈refineFactor (a + 2) hCost⌉₊
  obtain ⟨C, d, h⟩ := hierarchyM_bound 12 a hCost k
  refine ⟨k, C, d, fun Q => ⟨Q.scalarM_sound a hCost k, ?_, Q.scalarLaw_almost (Nat.le_ceil _)⟩⟩
  intro V inst
  exact h (Settings.settingsM (V := V) (a + 2))
    (fun x => Settings.settingsM_within (a + 2) x hCost) Q

end BlockFlow.MaxFlow.Input
