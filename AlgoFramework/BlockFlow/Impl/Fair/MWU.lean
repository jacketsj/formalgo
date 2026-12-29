import BlockFlow.Impl.Fair.Response
import BlockFlow.Approx.Fair.Oracle

/-!
# Opaque bounded multiplicative-weights loop

Use the actual sparse weighted response and update both signed
constraints after each fitted action. A violated cut stops the
loop immediately. Otherwise retain the actual flow list for the
final mean, with the same chronological order as the generic
multiplicative-weights analysis.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords BlockFlow.Gen Finset

variable {V : Type} [Inhabited V] {n m L : ℕ} (G : Digraph n m)
variable (d : RowData n m L) (members : Vector (List (Fin L)) n)
variable (u : BoxData V m) (b : Fin n → V) (zero one ρ : V) (inv : Fin L → V)

/-- Execute a bounded number of weighted responses. The list of actions
is consumed only on the successful mean-flow branch. -/
def runWeightsM : ℕ → (Fin L → V × V) → Method (OpRet V) (Sum (Vector Bool n) (List (Fin m → V)))
  | 0, _ => pure (.inr [])
  | k + 1, w => do
    let out ← responseM G d members u b zero inv w
    match out with
    | .inl S => pure (.inl S)
    | .inr a =>
      let next ← updateM d zero one ρ inv a.error w
      let result ← runWeightsM k next
      pure (result.map id (List.cons a.flow))

/-- One full response and update price. -/
def weightStepFee (n m L memberships rowSize : ℕ) : ℕ :=
  responseFee n m L memberships + (rowSize + 6 * L)

-- Sketch: Every step pays at most its response and update fee.
-- A certificate omits all remaining responses.
theorem runWeightsM_within (K : ℕ) (w : Fin L → V × V) (hCost : ℕ) :
    (runWeightsM G d members u b zero one ρ inv K w).Within (opFee hCost)
      (K * weightStepFee n m L (Buckets.size members) d.vertexSize) := by
  induction K generalizing w with
  | zero => exact Method.within_pure _ _
  | succ K ih =>
    unfold runWeightsM
    refine ((responseM_within G d members u b zero inv w hCost).bind
      (m := (d.vertexSize + 6 * L) + K * weightStepFee n m L (Buckets.size members) d.vertexSize) ?_).mono ?_
    · intro out
      cases out with
      | inl S => exact Method.within_pure _ _
      | inr a =>
        exact (updateM_within d zero one ρ inv a.error w hCost).bind
          (fun next => (ih next).bind (m := 0) (fun _ => Method.within_pure _ _))
    · unfold weightStepFee
      rw [Nat.add_mul]
      omega

/-- The successful action list contains exactly the allowed count. -/
def ResultLength (K : ℕ) : Sum (Vector Bool n) (List (Fin m → V)) → Prop
  | .inl _ => True
  | .inr xs => xs.length = K

-- Sketch: A completed action path prepends exactly one flow per step,
-- independent of the replies' scalar values.
theorem runWeightsM_length (K : ℕ) (w : Fin L → V × V) :
    (runWeightsM G d members u b zero one ρ inv K w).Ensures (ResultLength K) := by
  induction K generalizing w with
  | zero => rfl
  | succ K ih =>
    unfold runWeightsM
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro out
    cases out with
    | inl S => trivial
    | inr a =>
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro next
      rw [Method.ensures_bind]
      apply (ih next).weaken
      intro out ho
      cases out with
      | inl S => trivial
      | inr xs => change xs.length + 1 = K + 1; exact congrArg (· + 1) ho

end BlockFlow.Impl.Fair
