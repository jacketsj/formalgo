import BlockFlow.Impl.CMGGame.RunMeasure
import BlockFlow.Impl.CMGGame.RoundedRoundMeasure
import BlockFlow.Impl.CMGGame.RoundedRun

/-!
# Eager measured rounded game replay

The same bounded sign tape, history count and structural allowance
apply to each rounded round. Discarding the structural meter yields
the certified rounded game computation.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Impl.CMGPrep

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)
variable (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
variable (round : V → Method (OpRet V) V) (p : Prepared V n) (call : MeasuredFairCall V n m)

/-- Measured game fuel loop, including the actual eager matching
in every reached unbalanced round. -/
def roundedRunMeasured : ℕ → List (Fin n → Bool) → State V n m →
    Method (OpRet V) (Charged (Option (State V n m)))
  | 0, _, s => pure ⟨some s, 4⟩
  | _ + 1, [], s => pure ⟨some s, 4⟩
  | fuel + 1, σ :: xs, s => do
    let bal ← balancedM p s.removedBit
    if bal then pure ⟨some s, balanceBill n⟩
    else
      let next ← roundedRoundMeasured G c parent φ ε round p call s σ
      match next.value with
      | none => pure ⟨none, balanceBill n + next.cost⟩
      | some t =>
        let rest ← roundedRunMeasured fuel xs t
        pure ⟨rest.value, balanceBill n + next.cost + rest.cost⟩

-- Sketch: The balance decisions are identical, and the erased
-- measured round and bounded continuation give the original loop.
theorem roundedRunMeasured_value (fuel : ℕ) (xs : List (Fin n → Bool)) (s : State V n m) :
    Charged.value <$> roundedRunMeasured G c parent φ ε round p call fuel xs s =
      roundedRunM G c parent φ ε round p call.erase fuel xs s := by
  induction fuel generalizing xs s with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons σ xs =>
      unfold roundedRunMeasured roundedRunM
      rw [← bind_pure_comp, bind_assoc]
      apply congrArg (fun h => balancedM p s.removedBit >>= h)
      funext bal
      cases bal
      · simp only [Bool.false_eq_true, if_false, bind_assoc]
        conv_rhs => rw [← roundedRoundMeasured_value G, ← bind_pure_comp, bind_assoc]
        apply congrArg (fun h => roundedRoundMeasured G c parent φ ε round p call s σ >>= h)
        funext next
        simp only [pure_bind]
        cases h : next.value with
        | none => rfl
        | some t =>
          rw [bind_assoc]
          simp only [pure_bind]
          rw [bind_pure_comp, ih]
      · rfl

-- Sketch: The induction retains the actual history-length
-- postcondition of each successful round. The remaining fuel
-- bounds both the replay history and the number of rounds.
theorem roundedRunMeasured_work (T fuel : ℕ) (xs : List (Fin n → Bool)) (s : State V n m)
    (hcount : s.count + fuel ≤ T) (F : ℕ)
    (hf : ∀ caps, (call caps).Ensures (fun out => out.cost ≤ F)) :
    (roundedRunMeasured G c parent φ ε round p call fuel xs s).Ensures (fun out =>
      out.cost ≤ 4 + fuel * (balanceBill n + roundStructuralBudget n m T F)) := by
  let U := balanceBill n + roundStructuralBudget n m T F
  induction fuel generalizing xs s with
  | zero => simp [roundedRunMeasured]
  | succ fuel ih =>
    cases xs with
    | nil => exact (show 4 ≤ 4 + (fuel + 1) * U by omega)
    | cons σ xs =>
      unfold roundedRunMeasured
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro bal
      cases bal
      · simp only [Bool.false_eq_true, if_false, Method.ensures_bind]
        refine (roundedRoundMeasured_work G c parent φ ε round p call s σ F hf).weaken ?_
        intro next hnext
        have hr := hnext.1.trans (roundStructuralBudget_mono n m F (by omega : s.count ≤ T))
        cases h : next.value with
        | none =>
          apply (Method.ensures_pure _ _).mpr
          change balanceBill n + next.cost ≤ 4 + (fuel + 1) * U
          rw [Nat.add_mul, Nat.one_mul]
          dsimp [U]
          omega
        | some t =>
          have ht := hnext.2 t (by simp [h])
          rw [Method.ensures_bind]
          refine (ih xs t (by omega)).weaken ?_
          intro rest hrest
          apply (Method.ensures_pure _ _).mpr
          change balanceBill n + next.cost + rest.cost ≤ 4 + (fuel + 1) * U
          change rest.cost ≤ 4 + fuel * U at hrest
          rw [Nat.add_mul, Nat.one_mul]
          have hround : balanceBill n + next.cost ≤ U := Nat.add_le_add_left hr _
          omega
      · apply (Method.ensures_pure _ _).mpr
        change balanceBill n ≤ 4 + (fuel + 1) * U
        rw [Nat.add_mul, Nat.one_mul]
        dsimp [U]
        omega

end BlockFlow.Impl.CMGGame
