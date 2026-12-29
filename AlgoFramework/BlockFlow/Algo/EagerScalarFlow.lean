import BlockFlow.Algo.ScalarFlow
import BlockFlow.MaxFlow.Bridge.GraphMeasuredInstalled

/-!
# Scalar max flow with the eager measured hierarchy

The public driver uses the actual measured graph-channel installation.
Its eager stores, sparse record passes and hierarchy meters are run
inside every adaptive graph call. The public result discards the
graph-channel charge. Its request tree and exact scalar law equal
those of the already certified scalar maximum-flow method.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Impl.Sampling
open scoped ENNReal

variable (P : Input)

/-- Public eager method retaining the complete graph-service
structural charge on each adaptive path. -/
def graphMeasuredScalarM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    Method (Services.Reply V) (Return.Output × ℕ) :=
  graphMeasuredInstalledM stages (Settings.settingsM (a + 2)) a hCost k g

/-- Public eager scalar and binary method with the structural
graph-channel meter erased only at the final return. -/
def eagerScalarM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    Method (Services.Reply V) Return.Output :=
  Prod.fst <$> graphMeasuredScalarM a hCost k g

-- Sketch: Erase the aggregate graph meter, then erase the eager
-- graph implementation using exact equality of its request tree.
theorem eagerScalarM_eq {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    eagerScalarM (V := V) a hCost k g = scalarM a hCost k g := by
  unfold eagerScalarM graphMeasuredScalarM scalarM hierarchyM
  rw [graphMeasuredInstalledM_value, withEagerHierarchy_eq]

/-- Exact scalar and bit interpretation of the eager method. -/
noncomputable def eagerScalarLaw (a hCost k : ℕ) :=
  ((eagerScalarM a hCost k (Check.graph P)).interpret Services.exactService).map (Return.result P)

-- Sketch: Equal request trees have equal exact interpretations.
theorem eagerScalarLaw_eq (a hCost k : ℕ) :
    P.eagerScalarLaw a hCost k = P.scalarLaw a hCost k := by
  unfold eagerScalarLaw scalarLaw
  rw [eagerScalarM_eq]

-- Sketch: The original return gate is reached on the same reply
-- paths, giving soundness for arbitrary opaque replies.
theorem eagerScalarM_sound {V : Type} [Inhabited V] (a hCost k : ℕ) :
    (eagerScalarM (V := V) a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o := by
  rw [eagerScalarM_eq]
  exact P.scalarM_sound a hCost k

-- Sketch: The graph-channel execution is measured at the original
-- public shape and uses the certified scalar driver stages.
theorem graphMeasuredScalarM_bound (a k : ℕ) :
    ∃ C d : ℕ, ∀ {V : Type} [Inhabited V] (hCost : ℕ) (P : Input),
      (graphMeasuredScalarM (V := V) a hCost k (Check.graph P)).Ensures (fun out =>
        out.2 ≤ C * (P.m + 1) * P.inputBits ^ d) := by
  obtain ⟨C, d, h⟩ := graphMeasuredInstalledM_bound a k
  exact ⟨C, d, fun hCost P => h (Settings.settingsM (a + 2)) hCost stages stages_valid P⟩

-- Sketch: Transfer the exact same choices of uniform public
-- scalar/bit budget and success probability to the eager method.
theorem eager_scalar_flow (a hCost : ℕ) :
    ∃ k C d : ℕ, ∀ P : Input,
      (∀ {V : Type} [Inhabited V],
        (eagerScalarM (V := V) a hCost k (Check.graph P)).Ensures fun y =>
          ∀ o, Return.result P y = some o → P.MaxFlowSolved o) ∧
      (∀ {V : Type} [Inhabited V],
        (eagerScalarM (V := V) a hCost k (Check.graph P)).Within (Services.fee hCost)
          (C * (P.m + 1) * P.inputBits ^ d)) ∧
      Almost (P.eagerScalarLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  simpa only [eagerScalarM_eq, eagerScalarLaw_eq] using scalar_flow a hCost

end BlockFlow.MaxFlow.Input
