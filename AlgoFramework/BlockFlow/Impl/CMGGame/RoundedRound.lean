import BlockFlow.Impl.CMGGame.RoundEval
import BlockFlow.Impl.CMGPrep.GreedyMatching
import BlockFlow.Impl.Projection.RoundedReplay

/-!
# Rounded represented scalar round

Use the normalized fixed-grid projection and the common-denominator
greedy prune. The actual scalar cutoff, fair provider, and record
append retain the original sparse state and the D19 guarantees.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx Finset
open BlockFlow.Impl.Shortcut

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Replay on the fixed grid and evaluate the scalar cut selector. -/
def roundedSelectM (round : V → Method (OpRet V) V) (p : Prepared V n)
    (s : State V n m) (σ : Fin n → Bool) (active : List (Fin n)) :
    Method (OpRet V) (CMGSelector.CutLists n) := do
  let z ← Projection.normalizedReplayM round p.weights.padded s.replayHistory σ
  CMGSelector.select p.weights.padded z active

/-- Execute one unbalanced round using a fixed-capacity fair-call
provider. The fair-call implementation itself owns its scalar fee. -/
def roundedRoundM (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (round : V → Method (OpRet V) V) (p : Prepared V n) (call : FairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    Method (OpRet V) (Option (State V n m)) := do
  let active := activeBit p parent s.removedBit
  let cut ← roundedSelectM round p s σ (activeList p parent s.removedBit)
  let rightTable := RowMarks.paint true cut.right (Vector.replicate n false)
  let right := Method.readVector rightTable
  let caps ← roundCaps G c parent active right φ ε p.weights.actual
  let fair ← call caps
  match fair with
  | none => pure none
  | some f =>
    let blocked := f.blocked parent
    let rec ← CMGPrep.greedyMatchingM G φ f.f blocked (survivingLeft active right blocked) p.weights.actual
    pure (rec.map (s.advance blocked))

-- Sketch: Every successful path commits one result. This purely
-- structural postcondition holds for arbitrary opaque service replies
-- and is used to price the adaptive continuation by the history length.
theorem roundedRoundM_count (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (round : V → Method (OpRet V) V) (p : Prepared V n) (call : FairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    (roundedRoundM G c parent φ ε round p call s σ).Ensures (fun out =>
      ∀ t ∈ out, t.count = s.count + 1) := by
  unfold roundedRoundM
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro cut
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro caps
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro fair
  cases fair with
  | none => simp
  | some f =>
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro rec
    cases rec <;> simp [State.advance_count]


end BlockFlow.Impl.CMGGame
