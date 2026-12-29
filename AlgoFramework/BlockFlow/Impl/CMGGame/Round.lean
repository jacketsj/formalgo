import BlockFlow.Impl.CMGGame.Capacities
import BlockFlow.Impl.CMGGame.Weights
import BlockFlow.Impl.CMGGame.State

/-!
# One opaque cut-matching round

Replay the sparse history on the supplied sign vector, select the
right set, materialize that membership vector, construct the actual
auxiliary capacities and call the fair solver. Its clipped cut and
restricted left-active mask drive the indexed matching decomposition.
Only successful replies are committed to the next state.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx Finset
open BlockFlow.Impl.Shortcut

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- A round uses a right mask, a fair-cut block mask and the current
active mask to identify surviving left endpoints. -/
def survivingLeft (active right blocked : Fin n → Bool) (v : Fin n) : Bool :=
  active v && !right v && !blocked v

/-- Execute one unbalanced round using a fixed-capacity fair-call
provider. The fair-call implementation itself owns its scalar fee. -/
def roundM (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (p : Prepared V n) (call : FairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    Method (OpRet V) (Option (State V n m)) := do
  let active := activeBit p parent s.removedBit
  let cut ← CMGSelector.replaySelect p.weights.padded s.replayHistory σ
    (activeList p parent s.removedBit)
  let rightTable := RowMarks.paint true cut.right (Vector.replicate n false)
  let right := Method.readVector rightTable
  let caps ← roundCaps G c parent active right φ ε p.weights.actual
  let fair ← call caps
  match fair with
  | none => pure none
  | some f =>
    let blocked := f.blocked parent
    let rec ← CMGPrep.roundMatchingM G φ f.f blocked (survivingLeft active right blocked) p.weights.actual
    pure (rec.map (s.advance blocked))

/-- Scalar fee of one round with j previous matching lists. -/
def roundFee (n m j fairFee : ℕ) : ℕ :=
  (3 * n + j * ((m + 2 * n) * 8) + (20 * n + 13)) +
    ((6 + 5 * n) + (fairFee + CMGPrep.matchingFee n m))

-- Sketch: Replay uses the bounded record lists and the local active
-- list has at most n entries. Add the capacities, fair-call and
-- matching allowances along the actual branch of the method.
theorem roundM_within (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (p : Prepared V n) (call : FairCall V n m) (s : State V n m) (σ : Fin n → Bool)
    (hCost fairFee : ℕ) (hcall : ∀ caps, (call caps).Within (opFee hCost) fairFee) :
    (roundM G c parent φ ε p call s σ).Within (opFee hCost) (roundFee n m s.count fairFee) := by
  unfold roundM roundFee
  have hc := CMGSelector.replaySelect_bounded p.weights.padded s.replayHistory σ
    (activeList p parent s.removedBit) hCost (m + 2 * n) s.replayHistory_bounded
  rw [s.replayHistory_length] at hc
  have hn := activeList_length p parent s.removedBit
  refine (hc.mono (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hn) 13) _)).bind ?_
  intro cut
  refine (roundCaps_within G c parent _ _ φ ε p.weights.actual hCost).bind ?_
  intro caps
  refine (hcall caps).bind ?_
  intro fair
  cases fair with
  | none => exact Method.within_pure _ _
  | some f =>
    exact (CMGPrep.roundMatchingM_within G φ f.f _ _ p.weights.actual hCost).bind
      (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: Every successful path commits one result. This purely
-- structural postcondition holds for arbitrary opaque service replies
-- and is used to price the adaptive continuation by the history length.
theorem roundM_count (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (p : Prepared V n) (call : FairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    (roundM G c parent φ ε p call s σ).Ensures (fun out =>
      ∀ t ∈ out, t.count = s.count + 1) := by
  unfold roundM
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
