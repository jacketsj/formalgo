import BlockFlow.MaxFlow.Locate.Stored
import BlockFlow.MaxFlow.Locate.Budget

/-!
# Public proposal method after verified normalization

The program receives a compact graph as raw endpoint triples.
Invalid terminal words produce an empty proposal. All numerical
operations are delegated through the opaque scalar interface.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.MaxFlow.Check BlockFlow.Impl.Stage
open scoped ENNReal

/-- A family of local solvers indexed by the graph that was read. -/
abbrev Solver (V T : Type) := ∀ Q : Input, ℕ → Q.Improver V T

variable {V T : Type} [Inhabited V]

/-- Run the indexed search and export only the value and edge flow words. -/
def proposeM (u : Solver V T) (g : Graph) (ts : List (List T)) :
    Method (OpRet V) (ℕ × List ℕ) := do
  match readGraph g with
  | none => pure (0, [])
  | some Q =>
    let z ← Q.locateM Q.endpoints Q.capacities (u Q) ts
    pure (Q.sendFlow z)

-- Sketch: Substitute normalization correctness, then read the compact instance.
theorem proposeM_eq (u : Solver V T) (r : Pack.Output) (hr : Pack.Valid (graph P) r)
    (ts : List (List T)) :
    proposeM u r.1 ts = (do
      let z ← P.normalized.locateM P.normalized.endpoints P.normalized.capacities
        (u P.normalized) ts
      pure (P.normalized.sendFlow z)) := by
  rw [proposeM, P.readGraph_pack r hr]

-- Sketch: The proposed value and flow carry no additional scalar charge.
theorem proposeM_within (u : Solver V T) (r : Pack.Output) (hr : Pack.Valid (graph P) r)
    {hCost refine : ℕ} (hu : P.normalized.Priced (u P.normalized) hCost refine)
    (ts : List (List T)) :
    (proposeM u r.1 ts).Within (opFee hCost)
      ((P.normalized.searchBudget + 1) *
        P.normalized.thresholdFee (Gen.scaleBits P.normalized.decisionScale) refine) := by
  rw [P.proposeM_eq u r hr]
  exact (P.normalized.locateM_within _ _ _ P.normalized.endpoints_eq
    P.normalized.capacities_eq hu ts).bind (m := 0) fun _ => Method.within_pure _ _

/-- Expose the compact graph's distribution of adaptive search tickets. -/
noncomputable def publicTickets (u : Solver ℝ T)
    (draw : ℕ → P.normalized.Setup →
      Cursor ℝ P.normalized.n P.normalized.redEdges P.normalized.redEdges → PMF T) :=
  P.normalized.searchTickets P.normalized.endpoints P.normalized.capacities (u P.normalized) draw

end BlockFlow.MaxFlow.Input
