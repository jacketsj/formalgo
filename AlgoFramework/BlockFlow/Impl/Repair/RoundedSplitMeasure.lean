import BlockFlow.Impl.Repair.SplitMeasure
import BlockFlow.Impl.CMGGame.RoundedRunMeasure
import BlockFlow.Impl.Repair.RoundedSplit

/-!
# Eager measured rounded split

Reuse the measured fair and repair branches with the eager rounded
game. Both the scalar result and its complete structural allowance
have the preceding proved contracts.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Actual split with measured game and repair work. -/
def roundedSplitMeasured (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : MeasuredFairCall V n m) (tape : List (Fin n → Bool)) :
    Method (OpRet V) (Charged (Option (SplitData n))) := do
  let p ← prepareWeights G c P parent T
  let out ← CMGGame.roundedRunMeasured G c parent φ ε round p game T tape (State.initial V n m)
  let bill := prepareBill n m + out.cost
  match out.value with
  | none => pure ⟨none, bill⟩
  | some s =>
    let bal ← balancedM p s.removedBit
    if bal then pure ⟨some ⟨s.removed, true⟩, bill + balanceBill n⟩
    else
      let caps ← repairCaps G c parent s.removedBit φ ε p.weights.actual
      let reply ← repair caps
      pure ⟨reply.value.map (fun f => repaired s f parent), bill + balanceBill n + repairBill n m + reply.cost⟩

-- Sketch: The preparation and numerical decisions are unchanged.
-- Erase the measured game and repair reply, leaving the same split.
theorem roundedSplitMeasured_value (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : MeasuredFairCall V n m) (tape : List (Fin n → Bool)) :
    Charged.value <$> roundedSplitMeasured G c P parent φ ε T round game repair tape =
      roundedSplitM G c P parent φ ε T round game.erase repair.erase tape := by
  unfold roundedSplitMeasured roundedSplitM
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => prepareWeights G c P parent T >>= h)
  funext p
  rw [bind_assoc]
  conv_rhs => rw [← CMGGame.roundedRunMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => CMGGame.roundedRunMeasured G c parent φ ε round p game T tape (State.initial V n m) >>= h)
  funext out
  simp only [pure_bind]
  cases ho : out.value with
  | none => rfl
  | some s =>
    rw [bind_assoc]
    apply congrArg (fun h => balancedM p s.removedBit >>= h)
    funext bal
    cases bal
    · simp only [Bool.false_eq_true, if_false, bind_assoc]
      apply congrArg (fun h => repairCaps G c parent s.removedBit φ ε p.weights.actual >>= h)
      funext caps
      simp only [MeasuredFairCall.erase, ← bind_pure_comp, bind_assoc, pure_bind]
    · rfl

-- Sketch: The measured game starts with an empty history and has
-- exactly T fuel. Its final balance pass may enter at most one
-- repair callback, whose measured work has its own uniform fee.
theorem roundedSplitMeasured_work (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : MeasuredFairCall V n m) (tape : List (Fin n → Bool))
    (Fgame Frepair : ℕ)
    (hg : ∀ caps, (game caps).Ensures (fun out => out.cost ≤ Fgame))
    (hr : ∀ caps, (repair caps).Ensures (fun out => out.cost ≤ Frepair)) :
    (roundedSplitMeasured G c P parent φ ε T round game repair tape).Ensures (fun out =>
      out.cost ≤ splitStructuralBudget n m T Fgame Frepair) := by
  unfold roundedSplitMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro p
  rw [Method.ensures_bind]
  refine (CMGGame.roundedRunMeasured_work G c parent φ ε round p game T T tape (State.initial V n m)
    (by simp [State.count, State.initial]) Fgame hg).weaken ?_
  intro out hout
  change out.cost ≤ runStructuralBudget n m T Fgame at hout
  cases ho : out.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    change prepareBill n m + out.cost ≤ _
    unfold splitStructuralBudget
    omega
  | some s =>
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro bal
    cases bal
    · simp only [Bool.false_eq_true, if_false, Method.ensures_bind]
      apply Method.any_reply
      intro caps
      refine (hr caps).weaken ?_
      intro reply hreply
      apply (Method.ensures_pure _ _).mpr
      change prepareBill n m + out.cost + balanceBill n + repairBill n m + reply.cost ≤ _
      unfold splitStructuralBudget
      omega
    · apply (Method.ensures_pure _ _).mpr
      change prepareBill n m + out.cost + balanceBill n ≤ _
      unfold splitStructuralBudget
      omega

end BlockFlow.Impl.Repair
