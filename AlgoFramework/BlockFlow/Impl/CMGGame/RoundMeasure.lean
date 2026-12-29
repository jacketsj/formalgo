import BlockFlow.Impl.CMGGame.Round
import BlockFlow.Impl.CMGPrep.MatchingMeasure

/-!
# Measured opaque cut-matching round

The sparse replay scans one vertex vector per earlier matching and
the stored endpoint records. The selector uses a bounded number of
active-vertex list passes. Capacities, masks and the new label array
use the local dimensions. Use the actual measured eager matching,
and allow a measured fair callback retaining its own structural fee.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Impl.CMGPrep

/-- A fair callback that retains its structural work charge. -/
abbrev MeasuredFairCall (V : Type) (n m : ℕ) :=
  (Fin (m + (n + (n + n))) → V) → Method (OpRet V) (Charged (Option (FairData V n m)))

/-- Erase the fair callback's structural meter. -/
def MeasuredFairCall.erase {V : Type} {n m : ℕ} (call : MeasuredFairCall V n m) :
    FairCall V n m := fun caps => Charged.value <$> call caps

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Uniform structural charge of the non-fair, non-shortcut
part of a round: local vector/list passes plus per-history
record conversion, replay copying and indexed endpoint updates.
The number of history records per matching is at most m+2n. -/
def roundLocalBudget (n m j : ℕ) : ℕ :=
  128 * (n + m + 1) + 48 * j * (n + m + 1)

/-- Charge the actual retained history record counts, one local
vertex-vector copy per stored matching, and the fixed local scans. -/
def roundVisitBill (s : State V n m) : ℕ :=
  128 * (n + m + 1) + 16 * (s.history.map fun x => x.records.length).sum +
    16 * s.count * (n + 1)

-- Sketch: Each history entry stores at most m+2n actual records,
-- so conversion, replay and vector copies fit the common allowance.
omit [Inhabited V] in
theorem roundVisitBill_le (s : State V n m) :
    roundVisitBill s ≤ roundLocalBudget n m s.count := by
  have hsum : (s.history.map fun x => x.records.length).sum ≤ s.count * (m + 2 * n) := by
    unfold State.count
    calc
      _ ≤ (s.history.map fun _ => m + 2 * n).sum :=
        List.sum_le_sum (fun x hx => s.bounded x hx)
      _ = _ := by simp [List.map_const', List.sum_replicate]
  unfold roundVisitBill roundLocalBudget
  calc
    _ ≤ 128 * (n + m + 1) + 16 * (s.count * (m + 2 * n)) + 16 * s.count * (n + 1) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum) _) _
    _ = 128 * (n + m + 1) + 16 * s.count * (m + 3 * n + 1) := by ring
    _ ≤ _ := by
      apply Nat.add_le_add_left
      calc
        _ ≤ 16 * s.count * (3 * (n + m + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

/-- Execute the actual round with the eager measured matching and
measured fair provider, retaining fees on failed branches as well. -/
def roundMeasured (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (p : Prepared V n) (call : MeasuredFairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    Method (OpRet V) (Charged (Option (State V n m))) := do
  let active := activeBit p parent s.removedBit
  let cut ← CMGSelector.replaySelect p.weights.padded s.replayHistory σ
    (activeList p parent s.removedBit)
  let rightTable := RowMarks.paint true cut.right (Vector.replicate n false)
  let right := Method.readVector rightTable
  let caps ← roundCaps G c parent active right φ ε p.weights.actual
  let fair ← call caps
  match fair.value with
  | none => pure ⟨none, roundVisitBill s + fair.cost⟩
  | some f =>
    let blocked := f.blocked parent
    let rec ← roundMatchingMeasured G φ f.f blocked (survivingLeft active right blocked) p.weights.actual
    pure ⟨rec.value.map (s.advance blocked), roundVisitBill s + fair.cost + rec.cost⟩

-- Sketch: The replay, cut and capacities are unchanged. Erase the
-- fair callback and the measured eager matching, then advance
-- exactly the original removed-mask and history state.
theorem roundMeasured_value (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (p : Prepared V n) (call : MeasuredFairCall V n m) (s : State V n m) (σ : Fin n → Bool) :
    Charged.value <$> roundMeasured G c parent φ ε p call s σ =
      roundM G c parent φ ε p call.erase s σ := by
  unfold roundMeasured roundM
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
    rw [← roundMatchingMeasured_value G, ← bind_pure_comp, bind_assoc]
    congr 1

/-- Non-fair matching/selection structural allowance plus the
supplied measured fair-pair fee. -/
def roundStructuralBudget (n m j F : ℕ) : ℕ :=
  roundLocalBudget n m j + F + matchingBudget n m

-- Sketch: The supplied fair call is uniformly charged. On success
-- apply the measured matching bound. Every actual successful state
-- advances the history count by one, regardless of returned numbers.
theorem roundMeasured_work (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (p : Prepared V n) (call : MeasuredFairCall V n m) (s : State V n m) (σ : Fin n → Bool)
    (F : ℕ) (hf : ∀ caps, (call caps).Ensures (fun out => out.cost ≤ F)) :
    (roundMeasured G c parent φ ε p call s σ).Ensures (fun out =>
      out.cost ≤ roundStructuralBudget n m s.count F ∧
        ∀ t ∈ out.value, t.count = s.count + 1) := by
  have hb := roundVisitBill_le s
  unfold roundMeasured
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
    refine (roundMatchingMeasured_work G φ f.f _ _ p.weights.actual).weaken ?_
    intro rec hrec
    apply (Method.ensures_pure _ _).mpr
    refine ⟨?_, ?_⟩
    · change roundVisitBill s + fair.cost + rec.cost ≤ roundStructuralBudget n m s.count F
      unfold roundStructuralBudget
      omega
    · cases hm : rec.value <;> simp [State.advance_count]

-- Sketch: A longer stored history can only increase its linear
-- replay and copy allowance.
theorem roundStructuralBudget_mono (n m F : ℕ) {j T : ℕ} (h : j ≤ T) :
    roundStructuralBudget n m j F ≤ roundStructuralBudget n m T F := by
  unfold roundStructuralBudget roundLocalBudget
  gcongr

end BlockFlow.Impl.CMGGame
