import BlockFlow.Impl.CMGPrep.MatchingMeasure
import BlockFlow.Impl.CMGPrep.GreedyMatching

/-!
# Eager measured greedy matching

Reuse the eager allocated-store decomposition. The greedy prune's
one target gather, bounded prefix extraction and single list scan
fit the existing 16(m+2n+1) structural visit allowance. Its erased
method is the certified greedy matching computation.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Impl.Shortcut

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Actual eager matching with measured shortcut and local scans. -/
def greedyMatchingMeasured (φ : V) (f : Fin (m + (n + (n + n))) → V)
    (blocked left : Fin n → Bool) (d : Fin n → V) :
    Method (OpRet V) (Charged (Option (DecompositionReply V n))) := do
  let raw ← rawM G φ f blocked
  let dec ← decomposeMeasured G raw.flow raw.source raw.sink
  match dec.value with
  | none => pure ⟨none, rawBudget n m + dec.cost⟩
  | some out =>
    let records ← greedyPruneM d left (out.records.take (m + 2 * n))
    pure ⟨some {out with records := records}, rawBudget n m + dec.cost + pruneBudget n m⟩

-- Sketch: The same raw-flow input is supplied to the eager
-- decomposition, whose erased output equals the old decomposition.
-- The prune receives exactly the same bounded endpoint list.
theorem greedyMatchingMeasured_value (φ : V) (f : Fin (m + (n + (n + n))) → V)
    (blocked left : Fin n → Bool) (d : Fin n → V) :
    Charged.value <$> greedyMatchingMeasured G φ f blocked left d =
      greedyMatchingM G φ f blocked left d := by
  unfold greedyMatchingMeasured greedyMatchingM
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => rawM G φ f blocked >>= h)
  funext raw
  rw [bind_assoc]
  conv_rhs => rw [← decomposeMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => decomposeMeasured G raw.flow raw.source raw.sink >>= h)
  funext dec
  simp only [pure_bind]
  cases h : dec.value with
  | none => rfl
  | some out =>
    rw [bind_assoc]
    simp only [pure_bind]

-- Sketch: Sum the measured shortcut allowance with the bounded
-- raw-flow/preparation and endpoint-list prune passes.
theorem greedyMatchingMeasured_work (φ : V) (f : Fin (m + (n + (n + n))) → V)
    (blocked left : Fin n → Bool) (d : Fin n → V) :
    (greedyMatchingMeasured G φ f blocked left d).Ensures (fun out =>
      out.cost ≤ matchingBudget n m) := by
  unfold greedyMatchingMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro raw
  rw [Method.ensures_bind]
  refine (decomposeMeasured_work G raw.flow raw.source raw.sink).weaken ?_
  intro dec hdec
  cases h : dec.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    change rawBudget n m + dec.cost ≤ matchingBudget n m
    unfold matchingBudget
    omega
  | some out =>
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro rs
    apply (Method.ensures_pure _ _).mpr
    change rawBudget n m + dec.cost + pruneBudget n m ≤ matchingBudget n m
    unfold matchingBudget
    omega


end BlockFlow.Impl.CMGPrep
