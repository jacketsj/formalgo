import BlockFlow.Impl.Fair.IterationMeasure
import BlockFlow.Impl.Fair.CorrectionMeasure
import BlockFlow.Impl.Fair.PairWith
import BlockFlow.Impl.Fair.LocalWork

/-!
# Measured actual fair pair

Execute the measured outer residual iteration, actual charged maximum
forest, measured exact correction and final rescale. The successful
result retains the original cut and flow. Both directed callbacks
keep their separate measured allowances, and the full structural
fee holds on arbitrary opaque reply paths, including early failures.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Final target and remainder passes, correction setup and rescale. -/
def finalizeScanBill (n m : ℕ) : ℕ := 48 * (n + m + 1)

/-- Actual measured finalization. -/
def finalizeMeasured (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (s t : Fin n) (ε q : V)
    (a : IterationData V n m) : Method (OpRet V) (Charged (Option (Fin m → V))) := do
  let target ← targetM s t a.value
  let b ← remainderM (storedGraph x) target a.flow
  let twentyfour ← Method.ask (R := OpRet V) (.const 24)
  let κ ← Method.ask (R := OpRet V) (.div ε twentyfour)
  let out ← correctFlowMeasured x p c call q κ (Nat.clog 2 m) b
  match out.value with
  | none => pure ⟨none, out.cost + finalizeScanBill n m⟩
  | some r =>
    let f ← rescaleM ε a.flow r
    pure ⟨some f, out.cost + finalizeScanBill n m⟩

-- Sketch: The same numerical target and residual precede the
-- measured correction. Erasing it leaves the original final rescale.
theorem finalizeMeasured_value (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (s t : Fin n) (ε q : V)
    (a : IterationData V n m) :
    Charged.value <$> finalizeMeasured x p c call s t ε q a =
      finalizeM x p c call.erase s t ε q a := by
  unfold finalizeMeasured finalizeM
  rw [← bind_pure_comp]
  simp only [bind_assoc]
  apply congrArg (fun h => targetM s t a.value >>= h)
  funext target
  apply congrArg (fun h => remainderM (storedGraph x) target a.flow >>= h)
  funext b
  congr 1
  funext twentyfour
  congr 1
  funext κ
  conv_rhs => rw [← correctFlowMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => correctFlowMeasured x p c call q κ (Nat.clog 2 m) b >>= h)
  funext out
  simp only [pure_bind]
  cases h : out.value with
  | none => rfl
  | some r =>
    rw [bind_assoc]
    simp only [pure_bind]

/-- Uniform finalization structural allowance with the actual
forest postorder dimension. -/
def finalizeStructuralBudget (n m vertices F : ℕ) : ℕ :=
  correctStructuralBudget n m vertices (Nat.clog 2 m) F + 8 + finalizeScanBill n m

-- Sketch: Add the common final scans and measured correction fee.
theorem finalizeMeasured_work (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : MeasuredRouteCall V n m) (s t : Fin n) (ε q : V)
    (a : IterationData V n m) (F : ℕ)
    (hc : ∀ b u caps S η, (call b u caps S η).Ensures (fun out => out.cost ≤ F)) :
    (finalizeMeasured x p c call s t ε q a).Ensures (fun out =>
      out.cost ≤ finalizeStructuralBudget n m p.vertices.length F) := by
  unfold finalizeMeasured
  simp only [Method.ensures_bind]
  apply Method.any_reply
  intro target
  apply Method.any_reply
  intro b
  apply Method.any_reply
  intro twentyfour
  apply Method.any_reply
  intro κ
  refine (correctFlowMeasured_work x p c call q κ (Nat.clog 2 m) b F hc).weaken ?_
  intro out hout
  cases h : out.value with
  | none => exact Nat.add_le_add_right hout _
  | some r =>
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro f
    exact Nat.add_le_add_right hout _

/-- Actual measured pair from two measured directed callbacks. -/
def pairMWithMeasured (x : Euler.Input n m) (c : Fin m → V)
    (outer correction : MeasuredRouteCall V n m) (s t : Fin n) (ε q : V) (N : ℕ) :
    Method (OpRet V) (Charged (Option (Vector Bool n × (Fin m → V)))) := do
  let params ← pairParamsM ε q N
  let out ← iterationMeasured (storedGraph x) c s t params.1 params.2 outer N
  let bill := out.cost + 16
  match out.value with
  | none => pure ⟨none, bill⟩
  | some a =>
    let forest ← maxForestM x c
    let finish ← finalizeMeasured x forest.value c correction s t ε q a
    let bill' := bill + forest.cost + finish.cost
    pure ⟨finish.value.map (fun f => (a.cut, f)), bill'⟩

-- Sketch: Erase the measured outer iteration and exact correction.
-- The maximum forest is the same actual charged value in both paths.
theorem pairMWithMeasured_value (x : Euler.Input n m) (c : Fin m → V)
    (outer correction : MeasuredRouteCall V n m) (s t : Fin n) (ε q : V) (N : ℕ) :
    Charged.value <$> pairMWithMeasured x c outer correction s t ε q N =
      pairMWith x c outer.erase correction.erase s t ε q N := by
  unfold pairMWithMeasured pairMWith
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => pairParamsM ε q N >>= h)
  funext params
  rw [bind_assoc]
  conv_rhs => rw [← iterationMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => iterationMeasured (storedGraph x) c s t params.1 params.2 outer N >>= h)
  funext out
  simp only [pure_bind]
  cases ho : out.value with
  | none => rfl
  | some a =>
    rw [bind_assoc]
    apply congrArg (fun h => maxForestM x c >>= h)
    funext forest
    rw [bind_assoc]
    conv_rhs => rw [← finalizeMeasured_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun h => finalizeMeasured x forest.value c correction s t ε q a >>= h)
    funext finish
    simp only [pure_bind]
    cases hf : finish.value <;> rfl

/-- Full structural fair-pair fee for supplied outer and correction
callback allowances. The actual maximum forest has n postorder entries. -/
def pairStructuralBudget (n m N Fouter Fcorrection : ℕ) : ℕ :=
  iterationStructuralBudget n m N Fouter + 16 + maxForestBudget n m +
    finalizeStructuralBudget n m n Fcorrection

-- Sketch: Outer failure omits all forest/correction work. A reached
-- maximum forest has the represented charged traversal bound and
-- exactly n entries; substitute it in the measured finalization.
theorem pairMWithMeasured_work (x : Euler.Input n m) (c : Fin m → V)
    (outer correction : MeasuredRouteCall V n m) (s t : Fin n) (ε q : V)
    (N Fouter Fcorrection : ℕ)
    (ho : ∀ b u caps S η, (outer b u caps S η).Ensures (fun out => out.cost ≤ Fouter))
    (hr : ∀ b u caps S η, (correction b u caps S η).Ensures (fun out => out.cost ≤ Fcorrection)) :
    (pairMWithMeasured x c outer correction s t ε q N).Ensures (fun out =>
      out.cost ≤ pairStructuralBudget n m N Fouter Fcorrection) := by
  unfold pairMWithMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro params
  rw [Method.ensures_bind]
  refine (iterationMeasured_work (storedGraph x) c s t params.1 params.2 outer N Fouter ho).weaken ?_
  intro out hout
  cases h : out.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    change out.cost + 16 ≤ _
    unfold pairStructuralBudget
    omega
  | some a =>
    rw [Method.ensures_bind]
    exact (Method.ensures_both (maxForestM_work x c) (maxForestM_length x c)).weaken (fun forest hf => by
      rw [Method.ensures_bind]
      refine (finalizeMeasured_work x forest.value c correction s t ε q a Fcorrection hr).weaken ?_
      intro finish hfinish
      apply (Method.ensures_pure _ _).mpr
      change out.cost + 16 + forest.cost + finish.cost ≤ _
      rw [hf.2] at hfinish
      unfold pairStructuralBudget
      omega)

end BlockFlow.Impl.Fair
