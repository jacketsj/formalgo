import BlockFlow.MaxFlow.Bridge.ScopeBudget
import BlockFlow.Impl.Services.Hierarchy

/-!
# Maximum flow with a concrete hierarchy algorithm

No caller supplies graph cuts. The driver computes each family
from the adjusted weights using the public clustering hierarchy.
Its local and solver lotteries both consume fresh binary questions.
The bounds here charge all scalar requests and all random bits.
The cost of structural operations remains a distinct obligation.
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

/-- The local error exponent pays for adaptive threshold retries. -/
def hierarchyM {V : Type} [Inhabited V] (f : Controls V) (a hCost k : ℕ)
    (g : Check.Graph) : Method (Services.Reply V) Return.Output :=
  installedM stages (withHierarchy (a + 2) f) a hCost k g

-- Sketch: Even inaccurate or malicious scalar replies can only
-- lead to rejection or an exact certified answer.
theorem hierarchyM_sound {V : Type} [Inhabited V] (f : Controls V) (a hCost k : ℕ) :
    (hierarchyM f a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o :=
  P.installedM_sound stages_valid _ a hCost k

-- Sketch: Apply the polynomial hierarchy estimate at the scaled
-- graph size and absorb the settings cost in the public coefficient.
theorem hierarchyM_bound (u a hCost k : ℕ) :
    ∃ C d : ℕ, ∀ {V : Type} [Inhabited V] (f : Controls V),
      (∀ x, (f x).Within (opFee hCost) u) → ∀ P : Input,
        (hierarchyM f a hCost k (Check.graph P)).Within (Services.fee hCost)
          (C * (P.m + 1) * P.inputBits ^ d) := by
  obtain ⟨C, d, h⟩ := total_request_price (graphCoefficient_polylog (a + 2)) u a k
  refine ⟨C, d, ?_⟩
  intro V inst f hf P
  exact (P.installedM_within stages_valid _ a hCost k (withHierarchy_fits (a + 2) hf _)).mono (h P)

-- Sketch: The supplied settings promise applies to every legal
-- enumeration, in particular the represented hierarchy's actual rows.
theorem hierarchyM_almost {f : Controls ℝ} {a hCost k : ℕ}
    (hk : refineFactor (a + 2) hCost ≤ (k : ℝ))
    (hc : SettingsOK (a + 2) (fun x => evalExact (f x))) :
    Almost (((hierarchyM f a hCost k (Check.graph P)).interpret Services.exactService).map
      (Return.result P)) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) :=
  P.installedM_almost stages_valid _ _ _ _ hk (withHierarchy_ok _ f) hc

end BlockFlow.MaxFlow.Input
