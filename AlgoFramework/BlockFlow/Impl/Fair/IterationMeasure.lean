import BlockFlow.Impl.Fair.RoutingMeasure
import BlockFlow.Impl.Fair.Iteration

/-!
# Measured outer fair iteration

The outer residual step gathers a directed box, scans its residual,
and either stops or forms a new terminal target. A continuing step
uses the actual measured route callback, and its advance consists
of a bounded number of edge and vertex vector passes. The fuel
sums the structural charges on all paths.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Local noncallback box, residual, target and advance scans. -/
def outerStepBill (n m : ℕ) : ℕ := 64 * (n + m + 1)

/-- One actual measured residual step. -/
def stepMeasured (c : Fin m → V) (s t : Fin n) (θ η : V) (call : MeasuredRouteCall V n m)
    (a : IterationData V n m) :
    Method (OpRet V) (Charged (Option (Sum (IterationData V n m) (IterationData V n m)))) := do
  let u ← boxM G c a.flow a.cut θ
  let residual ← residualM G u a.cut
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let stopped : Bool ← Method.ask (R := OpRet V) (.le residual zero)
  if stopped then pure ⟨some (.inl a), outerStepBill n m⟩
  else
    let two ← Method.ask (R := OpRet V) (.const 2)
    let τ ← Method.ask (R := OpRet V) (.div residual two)
    let b ← targetM s t τ
    let out ← call b u c a.cut η
    match out.value with
    | none => pure ⟨none, outerStepBill n m + out.cost⟩
    | some r =>
      let next ← advanceM G a u τ r
      pure ⟨some (.inr next), outerStepBill n m + out.cost⟩

-- Sketch: Erase the measured directed reply. The stop comparison,
-- half-target and advance use the same requests as the original step.
theorem stepMeasured_value (c : Fin m → V) (s t : Fin n) (θ η : V)
    (call : MeasuredRouteCall V n m) (a : IterationData V n m) :
    Charged.value <$> stepMeasured G c s t θ η call a = stepM G c s t θ η call.erase a := by
  unfold stepMeasured stepM
  rw [← bind_pure_comp]
  simp only [bind_assoc]
  apply congrArg (fun h => boxM G c a.flow a.cut θ >>= h)
  funext u
  apply congrArg (fun h => residualM G u a.cut >>= h)
  funext residual
  congr 1
  funext zero
  congr 1
  funext stopped
  cases stopped
  · simp only [Bool.false_eq_true, if_false, bind_assoc]
    congr 1
    funext two
    congr 1
    funext τ
    congr 1
    funext b
    simp only [MeasuredRouteCall.erase, ← bind_pure_comp, bind_assoc, pure_bind]
    apply congrArg (fun h => call b u c a.cut η >>= h)
    funext out
    cases h : out.value <;> simp
  · rfl

-- Sketch: The noncallback scans have fixed original-graph
-- dimensions. A continuing step adds one callback fee.
theorem stepMeasured_work (c : Fin m → V) (s t : Fin n) (θ η : V)
    (call : MeasuredRouteCall V n m) (a : IterationData V n m) (F : ℕ)
    (hc : ∀ b u caps S η, (call b u caps S η).Ensures (fun out => out.cost ≤ F)) :
    (stepMeasured G c s t θ η call a).Ensures (fun out => out.cost ≤ outerStepBill n m + F) := by
  unfold stepMeasured
  simp only [Method.ensures_bind]
  apply Method.any_reply
  intro u
  apply Method.any_reply
  intro residual
  apply Method.any_reply
  intro zero
  apply Method.any_reply
  intro stopped
  cases stopped
  · simp only [Bool.false_eq_true, if_false, Method.ensures_bind]
    apply Method.any_reply
    intro two
    apply Method.any_reply
    intro τ
    apply Method.any_reply
    intro b
    refine (hc b u c a.cut η).weaken ?_
    intro out hout
    cases h : out.value
    · exact Nat.add_le_add_left hout _
    · rw [Method.ensures_bind]
      apply Method.any_reply
      intro next
      exact Nat.add_le_add_left hout _
  · exact Nat.le_add_right _ _

variable (c : Fin m → V) (s t : Fin n) (θ η : V) (call : MeasuredRouteCall V n m)

/-- Bounded actual measured residual iteration. -/
def iterateMeasured : ℕ → IterationData V n m →
    Method (OpRet V) (Charged (Option (IterationData V n m)))
  | 0, a => pure ⟨some a, 4⟩
  | k + 1, a => do
    let out ← stepMeasured G c s t θ η call a
    match out.value with
    | none => pure ⟨none, out.cost⟩
    | some (.inl stopped) => pure ⟨some stopped, out.cost⟩
    | some (.inr next) =>
      let rest ← iterateMeasured k next
      pure ⟨rest.value, out.cost + rest.cost⟩

-- Sketch: Erase the current measured step and, if it advances,
-- erase the recursive continuation, retaining the same iteration state.
theorem iterateMeasured_value (k : ℕ) (a : IterationData V n m) :
    Charged.value <$> iterateMeasured G c s t θ η call k a =
      iterateM G c s t θ η call.erase k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold iterateMeasured iterateM
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← stepMeasured_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun h => stepMeasured G c s t θ η call a >>= h)
    funext out
    simp only [pure_bind]
    cases h : out.value with
    | none => rfl
    | some r =>
      cases r with
      | inl _ => rfl
      | inr next =>
        rw [bind_assoc]
        simp only [pure_bind]
        rw [bind_pure_comp, ih]

-- Sketch: Every reached step pays its uniform callback plus local
-- pass charge. Recursion consumes one fuel unit.
theorem iterateMeasured_work (k : ℕ) (a : IterationData V n m) (F : ℕ)
    (hc : ∀ b u caps S η, (call b u caps S η).Ensures (fun out => out.cost ≤ F)) :
    (iterateMeasured G c s t θ η call k a).Ensures (fun out =>
      out.cost ≤ 4 + k * (outerStepBill n m + F)) := by
  let U := outerStepBill n m + F
  induction k generalizing a with
  | zero => simp [iterateMeasured]
  | succ k ih =>
    unfold iterateMeasured
    rw [Method.ensures_bind]
    refine (stepMeasured_work G c s t θ η call a F hc).weaken ?_
    intro out hout
    have hs : U ≤ 4 + (k + 1) * U := by rw [Nat.add_mul, Nat.one_mul]; omega
    cases h : out.value with
    | none => exact hout.trans hs
    | some r =>
      cases r with
      | inl _ => exact hout.trans hs
      | inr next =>
        rw [Method.ensures_bind]
        refine (ih next).weaken ?_
        intro rest hrest
        apply (Method.ensures_pure _ _).mpr
        change out.cost + rest.cost ≤ 4 + (k + 1) * U
        change rest.cost ≤ 4 + k * U at hrest
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Start singleton source cut and run the actual measured controller. -/
def iterationMeasured (N : ℕ) : Method (OpRet V) (Charged (Option (IterationData V n m))) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let out ← iterateMeasured G c s t θ η call N (initialData s zero)
  pure ⟨out.value, out.cost + 4 * (n + 1)⟩

-- Sketch: The singleton mask initialization is the original initialization.
theorem iterationMeasured_value (N : ℕ) :
    Charged.value <$> iterationMeasured G c s t θ η call N = iterationM G c s t θ η call.erase N := by
  unfold iterationMeasured iterationM
  rw [← bind_pure_comp, bind_assoc]
  congr 1
  funext zero
  rw [bind_assoc]
  simp only [pure_bind]
  rw [bind_pure_comp, iterateMeasured_value]

/-- Structural allowance for the initialized outer controller. -/
def iterationStructuralBudget (n m N F : ℕ) : ℕ :=
  4 + N * (outerStepBill n m + F) + 4 * (n + 1)

-- Sketch: One initial mask allocation adds to the actual loop charge.
theorem iterationMeasured_work (N F : ℕ)
    (hc : ∀ b u caps S η, (call b u caps S η).Ensures (fun out => out.cost ≤ F)) :
    (iterationMeasured G c s t θ η call N).Ensures (fun out =>
      out.cost ≤ iterationStructuralBudget n m N F) := by
  unfold iterationMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro zero
  rw [Method.ensures_bind]
  exact (iterateMeasured_work G c s t θ η call N (initialData s zero) F hc).weaken
    (fun out h => (Method.ensures_pure _ _).mpr (Nat.add_le_add_right h _))

end BlockFlow.Impl.Fair
