import BlockFlow.MaxFlow.Locate.Risk
import BlockFlow.Algo.VerifiedReturn

/-!
# Recovering a checked maximum flow from the represented search

The method supplies only the value and original-edge flow array of
the normalized instance. The compiled output relation includes the
residual cut and its public-label dictionary. The success proof uses
the local refinement risk directly, with no equality assumption
between the represented search law and an idealized decision oracle.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.MaxFlow.Check BlockFlow.Impl.Stage
open scoped ENNReal

/-- Emit an empty candidate if the numerical search aborted. -/
def sendFlow : Option (Proposal P.m) → ℕ × List ℕ
  | none => (0, [])
  | some (v, x) => (v, x.toList)

-- Sketch: Materialization and reindexing on a fixed vector are inverse.
theorem sendFlow_eq (z : Proposal P.m) :
    P.sendFlow (some z) = P.submit (P.decode z) := by
  have he : Vector.ofFn (vectorFn z.2) = z.2 := by
    apply Vector.ext
    intro i hi
    simp [vectorFn]
  exact congrArg (fun l => (z.1, l))
    ((congrArg Vector.toList he).symm.trans Vector.toList_ofFn)

-- Sketch: A retained maximum has the canonical accepting residual cut.
theorem accept_located {o : Option (Proposal P.normalized.m)} (h : P.normalized.Located o) :
    ∃ sol, P.acceptFlow (P.normalized.sendFlow o) = some sol ∧ P.MaxFlowSolved sol := by
  obtain ⟨f, rfl, hs⟩ := h
  rw [P.normalized.sendFlow_eq, P.acceptFlow_eq, P.submit_attach]
  exact P.accept_proposal hs

-- Sketch: The checked output relation agrees with the public recovery
-- function on every supported input, including failed search attempts.
theorem recover_located {Ω : Type} (μ : PMF Ω) (z : Ω → Option (Proposal P.normalized.m))
    (out : Ω → Return.Output)
    (hv : ∀ s ∈ μ.support, Return.Valid (graph P, P.normalized.sendFlow (z s)) (out s))
    {r : ℝ≥0∞} (hz : Almost (μ.map z) P.normalized.Located r) :
    Almost (Return.outputs P μ out) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol) r := by
  rw [Return.outputs_eq P μ (fun s => P.normalized.sendFlow (z s)) out hv]
  rw [Almost, PMF.toOuterMeasure_map_apply] at hz
  have h : Almost μ (fun s => P.normalized.Located (z s)) r := hz
  apply Almost.map
  exact h.monoOn fun _ _ good => P.accept_located good

end BlockFlow.MaxFlow.Input
