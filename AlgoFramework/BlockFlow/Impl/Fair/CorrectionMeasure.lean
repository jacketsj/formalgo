import BlockFlow.Impl.Fair.RoutingMeasure
import BlockFlow.Impl.Fair.Finalize

/-!
# Measured exact correction and finalization

The bounded symmetric contractions call the actual measured directed
solver. The leaf retains its charged forest postorder traversal.
Each contraction and recursive flow addition uses a fixed number of
vertex/edge scans. Erasing the structural meter preserves the original
correction and final rescale on every opaque reply path.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- The scaled capacity gather and empty cut. -/
def contractBill (n m : ℕ) : ℕ := 16 * (n + m + 1)

/-- Measured actual symmetric contraction. -/
def contractMeasured (call : MeasuredRouteCall V n m) (c : Fin m → V)
    (κ η : V) (b : Fin n → V) : Method (OpRet V) (Charged (Option (Fin m → V))) := do
  let caps ← scaleCapsM κ c
  let reply ← call b ⟨caps, caps⟩ caps (Vector.replicate n false) η
  let bill := contractBill n m + reply.cost
  match reply.value with
  | some (.inr f) => pure ⟨some f, bill⟩
  | _ => pure ⟨none, bill⟩

-- Sketch: Erasing the callback meter leaves the same accepted
-- flow or failed contraction.
theorem contractMeasured_value (call : MeasuredRouteCall V n m) (c : Fin m → V)
    (κ η : V) (b : Fin n → V) :
    Charged.value <$> contractMeasured call c κ η b = contractM call.erase c κ η b := by
  unfold contractMeasured contractM
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => scaleCapsM κ c >>= h)
  funext caps
  simp only [MeasuredRouteCall.erase, ← bind_pure_comp, bind_assoc, pure_bind]
  apply congrArg (fun h => call b ⟨caps, caps⟩ caps (Vector.replicate n false) η >>= h)
  funext out
  cases h : out.value with
  | none => rfl
  | some z => cases z <;> rfl

-- Sketch: Add the capacity/empty-mask passes to the callback's
-- actual measured fee on all outcomes.
theorem contractMeasured_work (call : MeasuredRouteCall V n m) (c : Fin m → V)
    (κ η : V) (b : Fin n → V) (F : ℕ)
    (hc : ∀ b u caps S η, (call b u caps S η).Ensures (fun out => out.cost ≤ F)) :
    (contractMeasured call c κ η b).Ensures (fun out => out.cost ≤ contractBill n m + F) := by
  unfold contractMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro caps
  rw [Method.ensures_bind]
  refine (hc b ⟨caps, caps⟩ caps _ η).weaken ?_
  intro out hout
  cases h : out.value with
  | none => exact Nat.add_le_add_left hout _
  | some z => cases z <;> exact Nat.add_le_add_left hout _

/-- Remainder gather and flow addition at one contraction depth. -/
def correctionStepBill (n m : ℕ) : ℕ := 32 * (n + m + 1)

/-- The measured actual correction loop. In case of failure,
retain the contraction/recursion fees already consumed. -/
def correctLoopMeasured (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (two η : V) :
    ℕ → V → (Fin n → V) → Method (OpRet V) (Charged (Option (Fin m → V)))
  | 0, _, b => do
    let z ← scalarRouteM x p b
    pure ⟨some (vectorFn z.value), z.cost⟩
  | k + 1, κ, b => do
    let out ← contractMeasured call c κ η b
    match out.value with
    | none => pure ⟨none, out.cost⟩
    | some f =>
      let d ← remainderM (storedGraph x) b f
      let next ← Method.ask (R := OpRet V) (.div κ two)
      let rest ← correctLoopMeasured x p c call two η k next d
      match rest.value with
      | none => pure ⟨none, out.cost + rest.cost + correctionStepBill n m⟩
      | some g =>
        let sum ← addRoutingM f g
        pure ⟨some sum, out.cost + rest.cost + correctionStepBill n m⟩

-- Sketch: Erase the measured contraction and then the recursive
-- correction. At the base, the charged forest route has the same
-- exact represented flow as the original leaf.
theorem correctLoopMeasured_value (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (two η : V)
    (k : ℕ) (κ : V) (b : Fin n → V) :
    Charged.value <$> correctLoopMeasured x p c call two η k κ b =
      correctLoopM x p c call.erase two η k κ b := by
  induction k generalizing κ b with
  | zero =>
    unfold correctLoopMeasured correctLoopM
    rw [← bind_pure_comp, bind_assoc]
    congr 1
  | succ k ih =>
    unfold correctLoopMeasured correctLoopM
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← contractMeasured_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun h => contractMeasured call c κ η b >>= h)
    funext out
    simp only [pure_bind]
    cases h : out.value with
    | none => rfl
    | some f =>
      simp only [bind_assoc]
      apply congrArg (fun h => remainderM (storedGraph x) b f >>= h)
      funext d
      congr 1
      funext next
      conv_rhs => rw [← ih next d, ← bind_pure_comp, bind_assoc]
      apply congrArg (fun h => correctLoopMeasured x p c call two η k next d >>= h)
      funext rest
      simp only [pure_bind]
      cases hr : rest.value with
      | none => rfl
      | some g =>
        rw [bind_assoc]
        simp only [pure_bind]

/-- Correction structural allowance with a forest of given postorder
length and a uniform measured directed callback fee. -/
def correctStructuralBudget (n m vertices k F : ℕ) : ℕ :=
  4 * n + m + 12 * vertices + k * (contractBill n m + F + correctionStepBill n m)

-- Sketch: The actual leaf meter bounds its postorder visits.
-- At most k contractions and their linear remainder/addition passes
-- are reached; a failure omits the remaining recursion.
theorem correctLoopMeasured_work (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (two η : V)
    (k : ℕ) (κ : V) (b : Fin n → V) (F : ℕ)
    (hc : ∀ b u caps S η, (call b u caps S η).Ensures (fun out => out.cost ≤ F)) :
    (correctLoopMeasured x p c call two η k κ b).Ensures (fun out =>
      out.cost ≤ correctStructuralBudget n m p.vertices.length k F) := by
  let U := contractBill n m + F + correctionStepBill n m
  induction k generalizing κ b with
  | zero =>
    unfold correctLoopMeasured
    rw [Method.ensures_bind]
    exact (scalarRouteM_work x p b).weaken (fun z h =>
      (Method.ensures_pure _ _).mpr (by simpa [correctStructuralBudget] using h))
  | succ k ih =>
    unfold correctLoopMeasured
    rw [Method.ensures_bind]
    refine (contractMeasured_work call c κ η b F hc).weaken ?_
    intro out hout
    cases ho : out.value with
    | none =>
      apply (Method.ensures_pure _ _).mpr
      unfold correctStructuralBudget
      change out.cost ≤ 4 * n + m + 12 * p.vertices.length + (k + 1) * U
      rw [Nat.add_mul, Nat.one_mul]
      dsimp [U]
      omega
    | some f =>
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro d
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro next
      rw [Method.ensures_bind]
      refine (ih next d).weaken ?_
      intro rest hrest
      have hf : out.cost + rest.cost + correctionStepBill n m ≤
          correctStructuralBudget n m p.vertices.length (k + 1) F := by
        unfold correctStructuralBudget at hrest ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega
      cases hr : rest.value with
      | none => exact hf
      | some g =>
        rw [Method.ensures_bind]
        apply Method.any_reply
        intro sum
        exact hf

/-- Materialize the four shared correction constants once. -/
def correctFlowMeasured (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (q κ : V) (k : ℕ) (b : Fin n → V) :
    Method (OpRet V) (Charged (Option (Fin m → V))) := do
  let two ← Method.ask (R := OpRet V) (.const 2)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let den ← Method.ask (R := OpRet V) (.mul two q)
  let η ← Method.ask (R := OpRet V) (.div one den)
  let out ← correctLoopMeasured x p c call two η k κ b
  pure ⟨out.value, out.cost + 8⟩

-- Sketch: Erase the fee of the four-constant setup and the loop.
theorem correctFlowMeasured_value (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (q κ : V) (k : ℕ) (b : Fin n → V) :
    Charged.value <$> correctFlowMeasured x p c call q κ k b =
      correctFlowM x p c call.erase q κ k b := by
  unfold correctFlowMeasured correctFlowM
  rw [← bind_pure_comp]
  simp only [bind_assoc, pure_bind]
  congr 1
  funext two
  congr 1
  funext one
  congr 1
  funext den
  congr 1
  funext η
  rw [bind_pure_comp, correctLoopMeasured_value]

-- Sketch: The four shared constants add a constant structural block.
theorem correctFlowMeasured_work (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (q κ : V) (k : ℕ) (b : Fin n → V)
    (F : ℕ) (hc : ∀ b u caps S η, (call b u caps S η).Ensures (fun out => out.cost ≤ F)) :
    (correctFlowMeasured x p c call q κ k b).Ensures (fun out =>
      out.cost ≤ correctStructuralBudget n m p.vertices.length k F + 8) := by
  unfold correctFlowMeasured
  simp only [Method.ensures_bind]
  apply Method.any_reply
  intro two
  apply Method.any_reply
  intro one
  apply Method.any_reply
  intro den
  apply Method.any_reply
  intro η
  exact (correctLoopMeasured_work x p c call two η k κ b F hc).weaken
    (fun out h => (Method.ensures_pure _ _).mpr (Nat.add_le_add_right h _))

end BlockFlow.Impl.Fair
