import BlockFlow.Impl.CMGGame.RoundMeasure
import BlockFlow.Impl.CMGGame.RoundedRound
import BlockFlow.Impl.CMGPrep.GreedyMatchingMeasure

/-!
# Eager measured rounded round

The normalized replay uses two vertex gathers per history entry
and six scalar requests per record. Its vector/list movement fits
16 visits per local vertex or record in the retained round allowance;
the finite grid floor has its separate arithmetic cost. The greedy
matching retains the eagerly measured decomposition meter.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Impl.CMGPrep

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Execute the actual round with the eager measured matching and
measured fair provider, retaining fees on failed branches as well. -/
def roundedRoundMeasured (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (round : V → Method (OpRet V) V) (p : Prepared V n) (call : MeasuredFairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    Method (OpRet V) (Charged (Option (State V n m))) := do
  let active := activeBit p parent s.removedBit
  let cut ← roundedSelectM round p s σ (activeList p parent s.removedBit)
  let rightTable := RowMarks.paint true cut.right (Vector.replicate n false)
  let right := Method.readVector rightTable
  let caps ← roundCaps G c parent active right φ ε p.weights.actual
  let fair ← call caps
  match fair.value with
  | none => pure ⟨none, roundVisitBill s + fair.cost⟩
  | some f =>
    let blocked := f.blocked parent
    let rec ← greedyMatchingMeasured G φ f.f blocked (survivingLeft active right blocked) p.weights.actual
    pure ⟨rec.value.map (s.advance blocked), roundVisitBill s + fair.cost + rec.cost⟩

-- Sketch: The replay, cut and capacities are unchanged. Erase the
-- fair callback and the measured eager matching, then advance
-- exactly the original removed-mask and history state.
theorem roundedRoundMeasured_value (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (round : V → Method (OpRet V) V) (p : Prepared V n) (call : MeasuredFairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    Charged.value <$> roundedRoundMeasured G c parent φ ε round p call s σ =
      roundedRoundM G c parent φ ε round p call.erase s σ := by
  unfold roundedRoundMeasured roundedRoundM
  rw [← bind_pure_comp, bind_assoc]
  congr 1
  funext cut
  rw [bind_assoc]
  congr 1
  funext caps
  simp only [MeasuredFairCall.erase, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun next => call caps >>= next)
  funext fair
  simp only [pure_bind]
  cases h : fair.value with
  | none => rfl
  | some f =>
    rw [bind_assoc]
    simp only [pure_bind]
    rw [← greedyMatchingMeasured_value G, ← bind_pure_comp, bind_assoc]
    congr 1

-- Sketch: The supplied fair call is uniformly charged. On success
-- apply the measured matching bound. Every actual successful state
-- advances the history count by one, regardless of returned numbers.
theorem roundedRoundMeasured_work (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (round : V → Method (OpRet V) V) (p : Prepared V n) (call : MeasuredFairCall V n m) (s : State V n m) (σ : Fin n → Bool)
    (F : ℕ) (hf : ∀ caps, (call caps).Ensures (fun out => out.cost ≤ F)) :
    (roundedRoundMeasured G c parent φ ε round p call s σ).Ensures (fun out =>
      out.cost ≤ roundStructuralBudget n m s.count F ∧
        ∀ t ∈ out.value, t.count = s.count + 1) := by
  have hb := roundVisitBill_le s
  unfold roundedRoundMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro cut
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro caps
  rw [Method.ensures_bind]
  refine (hf caps).weaken ?_
  intro fair hfair
  cases h : fair.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    refine ⟨?_, by simp⟩
    change roundVisitBill s + fair.cost ≤ roundStructuralBudget n m s.count F
    unfold roundStructuralBudget
    omega
  | some f =>
    rw [Method.ensures_bind]
    refine (greedyMatchingMeasured_work G φ f.f _ _ p.weights.actual).weaken ?_
    intro rec hrec
    apply (Method.ensures_pure _ _).mpr
    refine ⟨?_, ?_⟩
    · change roundVisitBill s + fair.cost + rec.cost ≤ roundStructuralBudget n m s.count F
      unfold roundStructuralBudget
      omega
    · cases hm : rec.value <;> simp [State.advance_count]


end BlockFlow.Impl.CMGGame
