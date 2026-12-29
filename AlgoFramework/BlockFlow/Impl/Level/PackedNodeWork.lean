import BlockFlow.Impl.Level.PackedNode
import BlockFlow.Impl.PackedGraph.Work

/-!
# Concrete node work at arbitrary prepared parents

The actual local dimensions and their packed row representations
allow the fair providers to be priced by the parent's incidence mass.
The bound is independent of split correctness or depth certificates.
This module composes the two uniform fair allowances, the cut-matching
fuel, and the represented driver's affine pathwise bound.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.PackedGraph Finset

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))} (x : Input V G cuts L)

/-- Uniform allowances for the two actual local callbacks. Both are
required for every capacity input and on every reply path. -/
def Providers.Bounded (calls : Providers V n m) (T hCost B : ℕ) : Prop :=
  ∀ (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n),
    let prepared := (x.prepare vs hn scratch).1
    ∃ gameFee repairFee : ℕ,
      (∀ caps, ((calls prepared.2).1 caps).Within (opFee hCost) gameFee) ∧
      (∀ caps, ((calls prepared.2).2 caps).Within (opFee hCost) repairFee) ∧
      nodeFee (packedSize vs) prepared.1 T gameFee repairFee ≤ B * (1 + mass G vs)

-- Sketch: Apply the actual node's two-callback bound on the prepared
-- data and enlarge its fee to the local affine envelope.
theorem concreteNode_within (φ ε : V) (T hCost B : ℕ) (calls : Providers V n m)
    (h : Providers.Bounded x calls T hCost B) :
    NodeWithin x (concreteNode φ ε T calls) (queryFee hCost) B := by
  intro vs hn scratch
  obtain ⟨g, r, hg, hr, hfee⟩ := h vs hn scratch
  let d := (x.prepare vs hn scratch).1.2
  exact (nodeCore_within d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < vs.length)) φ ε T (calls d).1 (calls d).2
    hCost g r hg hr).mono hfee

-- Sketch: Sum the local allowances over the binary recursive driver,
-- whose affine resource charge uses the child's disjoint incidence mass.
theorem concreteLevel_within (φ ε : V) (T hCost B depth : ℕ) (calls : Providers V n m)
    (h : Providers.Bounded x calls T hCost B) :
    (levelM x (concreteNode φ ε T calls) depth).Within (queryFee hCost)
      (B * (1 + (3 * depth + 1) * (n + 2 * m))) :=
  levelM_within x _ _ (concreteNode_within x φ ε T hCost B calls h) depth

end BlockFlow.Impl.Level
