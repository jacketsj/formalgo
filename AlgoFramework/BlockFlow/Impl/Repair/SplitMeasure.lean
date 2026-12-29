import BlockFlow.Impl.CMGGame.RunMeasure
import BlockFlow.Impl.Repair.Split

/-!
# Measured game and repair split

Prepare the actual weight vectors and threshold, run the measured
game, and inspect its balance certificate. An unbalanced result
computes the actual repair capacities and calls its separately
measured fair provider. Each success retains the same local split
mask as the original method.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Structural allowance of the single weight/threshold preparation. -/
def prepareBill (n m : ℕ) : ℕ := 32 * (n + m + 1)

/-- Structural allowance for the optional repair capacities and
final mask pass. -/
def repairBill (n m : ℕ) : ℕ := 32 * (n + m + 1)

/-- Actual split with measured game and repair work. -/
def splitMeasured (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (game repair : MeasuredFairCall V n m) (tape : List (Fin n → Bool)) :
    Method (OpRet V) (Charged (Option (SplitData n))) := do
  let p ← prepareWeights G c P parent T
  let out ← CMGGame.runMeasured G c parent φ ε p game T tape (State.initial V n m)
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
theorem splitMeasured_value (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (game repair : MeasuredFairCall V n m) (tape : List (Fin n → Bool)) :
    Charged.value <$> splitMeasured G c P parent φ ε T game repair tape =
      splitM G c P parent φ ε T game.erase repair.erase tape := by
  unfold splitMeasured splitM
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => prepareWeights G c P parent T >>= h)
  funext p
  rw [bind_assoc]
  conv_rhs => rw [← CMGGame.runMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => CMGGame.runMeasured G c parent φ ε p game T tape (State.initial V n m) >>= h)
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

/-- Upper allowance for the measured game and the optional single
repair, excluding the shared packed-provider setup. -/
def splitStructuralBudget (n m T Fgame Frepair : ℕ) : ℕ :=
  prepareBill n m + runStructuralBudget n m T Fgame + balanceBill n + repairBill n m + Frepair

-- Sketch: The measured game starts with an empty history and has
-- exactly T fuel. Its final balance pass may enter at most one
-- repair callback, whose measured work has its own uniform fee.
theorem splitMeasured_work (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (game repair : MeasuredFairCall V n m) (tape : List (Fin n → Bool))
    (Fgame Frepair : ℕ)
    (hg : ∀ caps, (game caps).Ensures (fun out => out.cost ≤ Fgame))
    (hr : ∀ caps, (repair caps).Ensures (fun out => out.cost ≤ Frepair)) :
    (splitMeasured G c P parent φ ε T game repair tape).Ensures (fun out =>
      out.cost ≤ splitStructuralBudget n m T Fgame Frepair) := by
  unfold splitMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro p
  rw [Method.ensures_bind]
  refine (CMGGame.runMeasured_work G c parent φ ε p game T T tape (State.initial V n m)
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
