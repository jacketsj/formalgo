import BlockFlow.Impl.Services.Scope
import BlockFlow.Algo.ServiceFlow

/-!
# Replacing all graph and settings requests by scalar and bit methods

The front end supplies one common shape to the search and the
graph service. The linked method exposes only arithmetic and binary
questions. Its success proof uses independent contracts for the
two installed implementations.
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

/-- Read the reduced size and bit count from the packed header. -/
def serviceScope (z : Front.Output) : Services.Scope :=
  let n := z.1.1.1
  ⟨n, Pack.count z.1.1 + (2 * n + 2), z.2.2.2.2.1⟩

noncomputable def scope : Services.Scope := ⟨P.n, P.redEdges, scaleBits P.decisionScale⟩

-- Sketch: The compact vertex count and the preserved edge count
-- determine the reduced size. The header contains its scale bits.
theorem serviceScope_eq {s : Stages} (hs : s.Valid) :
    serviceScope (s.front (Check.graph P)) = P.normalized.scope := by
  have h := hs.front (Check.graph P)
  simp only [serviceScope, (h.1.2 P rfl).1, h.2.2 P rfl, Pack.count_graph]
  rfl

variable {V : Type} [Inhabited V]

/-- Use a single front-end result in both the control and numerical paths. -/
def installedM (s : Stages) (d : Services.Program V) (a hCost k : ℕ) (g : Check.Graph) :
    Method (Services.Reply V) Return.Output :=
  let z := s.front g
  let serv := d.restrict (serviceScope z)
  match readGraph z.1.1 with
  | none => pure (0, 0, [], [], [])
  | some Q => do
    let out ← (Q.middleM s a hCost k z.2).link serv.lower
    pure (Return.gated s.finish z.2.2.1 g (Q.sendFlow out))

variable {s : Stages} (hs : s.Valid) (d : Services.Program V) (a hCost k : ℕ)
include hs

-- Sketch: The local restriction is exactly the fixed public shape.
-- Move linking back over the pure guard and final return.
theorem installedM_eq :
    installedM s d a hCost k (Check.graph P) =
      (gatedM s a hCost k (Check.graph P)).link (d.restrict P.normalized.scope).lower := by
  have hf := hs.front (Check.graph P)
  simp only [installedM, gatedM, P.serviceScope_eq hs, P.readGraph_pack _ hf.1]
  rw [map_eq_pure_bind, Method.link_bind]
  rfl

-- Sketch: Linking cannot add an invalid successful path to a
-- method that already guarantees soundness for all replies.
theorem installedM_sound :
    (installedM s d a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o := by
  rw [P.installedM_eq hs]
  exact (P.gatedM_sound a hCost k hs).link _

-- Sketch: Each graph and settings question is replaced at its
-- advertised price. Solver bits retain their unit cost.
theorem installedM_within {c u : ℕ} (hp : d.Fits P.normalized.scope hCost c u) :
    (installedM s d a hCost k (Check.graph P)).Within (Services.fee hCost)
      (binaryFactor a k * (P.m + 1) * P.inputBits ^ 31 + 7480 * P.inputBits ^ 3 * (c + u)) := by
  rw [P.installedM_eq hs]
  exact (P.gatedM_within a hCost k hs c u).link _ (Services.Program.lower_fee _
    (d.restrict_priced _ hp))

-- Sketch: Interpret each implementation at the shared exact
-- service. Restriction is transparent at every public request.
theorem installedM_almost (p : Services.Program ℝ)
    (hk : refineFactor (a + 2) hCost ≤ (k : ℝ))
    (cf : FamiliesOK (a + 2) p.kernel.family) (cs : SettingsOK (a + 2) p.kernel.settings) :
    Almost (((installedM s p a hCost k (Check.graph P)).interpret Services.exactService).map
      (Return.result P)) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  rw [P.installedM_eq hs, Services.Program.law]
  refine P.service_flow hs hk (serv := (p.restrict P.normalized.scope).kernel) ?_ cs
  intro r hn hm he hw
  rw [Services.Program.restrict_family _ _ _ hn hm he]
  exact cf r hw

end BlockFlow.MaxFlow.Input
