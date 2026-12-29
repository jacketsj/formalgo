import BlockFlow.Impl.CMGGame.RoundMeasure
import BlockFlow.Impl.CMGGame.Run

/-!
# Measured bounded cut-matching replay

A balance test scans one local vertex vector. Each consumed sign
tape entry leads to at most one measured round. Its successful
history count increases by one, and the explicit fuel bounds the
entire structural fee independently of scalar and random replies.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Impl.CMGPrep

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)
variable (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
variable (p : Prepared V n) (call : MeasuredFairCall V n m)

/-- Structural allowance for one balance/continuation check. -/
def balanceBill (n : ℕ) : ℕ := 16 * (n + 1)

/-- Measured game fuel loop, including the actual eager matching
in every reached unbalanced round. -/
def runMeasured : ℕ → List (Fin n → Bool) → State V n m →
    Method (OpRet V) (Charged (Option (State V n m)))
  | 0, _, s => pure ⟨some s, 4⟩
  | _ + 1, [], s => pure ⟨some s, 4⟩
  | fuel + 1, σ :: xs, s => do
    let bal ← balancedM p s.removedBit
    if bal then pure ⟨some s, balanceBill n⟩
    else
      let next ← roundMeasured G c parent φ ε p call s σ
      match next.value with
      | none => pure ⟨none, balanceBill n + next.cost⟩
      | some t =>
        let rest ← runMeasured fuel xs t
        pure ⟨rest.value, balanceBill n + next.cost + rest.cost⟩

-- Sketch: The balance decisions are identical, and the erased
-- measured round and bounded continuation give the original loop.
theorem runMeasured_value (fuel : ℕ) (xs : List (Fin n → Bool)) (s : State V n m) :
    Charged.value <$> runMeasured G c parent φ ε p call fuel xs s =
      runM G c parent φ ε p call.erase fuel xs s := by
  induction fuel generalizing xs s with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons σ xs =>
      unfold runMeasured runM
      rw [← bind_pure_comp, bind_assoc]
      apply congrArg (fun h => balancedM p s.removedBit >>= h)
      funext bal
      cases bal
      · simp only [Bool.false_eq_true, if_false, bind_assoc]
        conv_rhs => rw [← roundMeasured_value G, ← bind_pure_comp, bind_assoc]
        apply congrArg (fun h => roundMeasured G c parent φ ε p call s σ >>= h)
        funext next
        simp only [pure_bind]
        cases h : next.value with
        | none => rfl
        | some t =>
          rw [bind_assoc]
          simp only [pure_bind]
          rw [bind_pure_comp, ih]
      · rfl

/-- Full upper charge of the game loop, including terminal control
and at most one round and one balance check per input sign. -/
def runStructuralBudget (n m T F : ℕ) : ℕ :=
  4 + T * (balanceBill n + roundStructuralBudget n m T F)

-- Sketch: The induction retains the actual history-length
-- postcondition of each successful round. The remaining fuel
-- bounds both the replay history and the number of rounds.
theorem runMeasured_work (T fuel : ℕ) (xs : List (Fin n → Bool)) (s : State V n m)
    (hcount : s.count + fuel ≤ T) (F : ℕ)
    (hf : ∀ caps, (call caps).Ensures (fun out => out.cost ≤ F)) :
    (runMeasured G c parent φ ε p call fuel xs s).Ensures (fun out =>
      out.cost ≤ 4 + fuel * (balanceBill n + roundStructuralBudget n m T F)) := by
  let U := balanceBill n + roundStructuralBudget n m T F
  induction fuel generalizing xs s with
  | zero => simp [runMeasured]
  | succ fuel ih =>
    cases xs with
    | nil => exact (show 4 ≤ 4 + (fuel + 1) * U by omega)
    | cons σ xs =>
      unfold runMeasured
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro bal
      cases bal
      · simp only [Bool.false_eq_true, if_false, Method.ensures_bind]
        refine (roundMeasured_work G c parent φ ε p call s σ F hf).weaken ?_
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
