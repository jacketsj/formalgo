import BlockFlow.Impl.Fair.ProviderBudget
import BlockFlow.Impl.Repair.SplitMeasure

/-!
# Measured compact game/repair node

The compact auxiliary graph and row plan is evaluated once. Its two
callbacks retain the actual fair-method structural meters. A zero-volume
parent terminates directly; a positive-volume parent requests the local
sign tape and runs the measured game and optional repair.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair
open BlockFlow.Impl.PackedGraph

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Allowance for the initial degree/parent-volume test. -/
def zeroBill (n m : ℕ) : ℕ := 32 * (n + m + 1)

/-- Allowance for tape record visits and round-control setup. -/
def tapeBill (n m T : ℕ) : ℕ := 2 * (T + 1) * (n + m + 1)

/-- Actual measured node, evaluating the shared provider plan once. -/
def nodeCoreMeasured (G : Digraph n m) (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : V) (T : ℕ)
    (plan : Charged (MeasuredFairCall V n m × MeasuredFairCall V n m)) :
    Method (Ret V) (Charged (Option (BlockFlow.Impl.Repair.SplitData n))) := do
  let done ← liftScalar (zeroWeightM G c P parent)
  let bill := plan.cost + zeroBill n m
  if done then pure ⟨none, bill⟩
  else
    let tape ← Method.ask (R := Ret V) (.signs n T)
    let out ← liftScalar (BlockFlow.Impl.Repair.splitMeasured G c P parent φ ε T
      plan.value.1 plan.value.2 tape)
    pure ⟨out.value, bill + tapeBill n m T + out.cost⟩

-- Sketch: Mapping a result commutes with replacing each scalar
-- request by its corresponding level request.
omit [Inhabited V] in
theorem liftScalar_map {A D : Type} (a : Method (OpRet V) A) (f : A → D) :
    f <$> liftScalar a = liftScalar (f <$> a) := by
  induction a with
  | done => rfl
  | call q k ih =>
    change Method.call (Query.scalar q) (fun x => f <$> liftScalar (k x)) =
      Method.call (Query.scalar q) (fun x => liftScalar (f <$> k x))
    exact congrArg (Method.call (Query.scalar q)) (funext ih)

-- Sketch: Erase the plan, tape, and split meters, preserving
-- the same zero-volume branch and local sign request.
theorem nodeCoreMeasured_value (G : Digraph n m) (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : V) (T : ℕ)
    (plan : Charged (MeasuredFairCall V n m × MeasuredFairCall V n m)) :
    Charged.value <$> nodeCoreMeasured G c P parent φ ε T plan =
      nodeCore G c P parent φ ε T plan.value.1.erase plan.value.2.erase := by
  unfold nodeCoreMeasured nodeCore
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => liftScalar (zeroWeightM G c P parent) >>= h)
  funext done
  cases done
  · simp only [Bool.false_eq_true, if_false, bind_assoc]
    apply congrArg (fun h => Method.ask (R := Ret V) (.signs n T) >>= h)
    funext tape
    simp only [pure_bind]
    rw [bind_pure_comp, liftScalar_map, BlockFlow.Impl.Repair.splitMeasured_value]
  · rfl

-- Sketch: The packed provider preparation is paid even on the
-- zero-volume branch; otherwise add the measured bounded split.
theorem nodeCoreMeasured_work (G : Digraph n m) (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : V) (T : ℕ)
    (plan : Charged (MeasuredFairCall V n m × MeasuredFairCall V n m)) (Fg Fr : ℕ)
    (hg : ∀ caps, (plan.value.1 caps).Ensures (fun out => out.cost ≤ Fg))
    (hr : ∀ caps, (plan.value.2 caps).Ensures (fun out => out.cost ≤ Fr)) :
    (nodeCoreMeasured G c P parent φ ε T plan).Ensures (fun out =>
      out.cost ≤ plan.cost + zeroBill n m + tapeBill n m T +
        BlockFlow.Impl.Repair.splitStructuralBudget n m T Fg Fr) := by
  unfold nodeCoreMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro done
  cases done
  · simp only [Bool.false_eq_true, if_false, Method.ensures_bind]
    apply Method.any_reply
    intro tape
    refine ((BlockFlow.Impl.Repair.splitMeasured_work G c P parent φ ε T
      plan.value.1 plan.value.2 tape Fg Fr hg hr).link _).weaken ?_
    intro out hout
    exact (Method.ensures_pure _ _).mpr (Nat.add_le_add_left hout _)
  · exact (Method.ensures_pure _ _).mpr (by dsimp; omega)

/-- Represented measured node callback, with its concrete fee. -/
abbrev MeasuredNodeCall {Q : Type} (R : Q → Type) (V : Type) (n m : ℕ) :=
  ∀ {a k l : ℕ}, Data V n m a k l →
    Method R (Charged (Option (BlockFlow.Impl.Repair.SplitData k)))

/-- Forget the structural meter of a node callback. -/
def MeasuredNodeCall.erase {Q : Type} {R : Q → Type}
    (call : MeasuredNodeCall R V n m) : NodeCall R V n m :=
  fun d => Charged.value <$> call d

/-- Concrete measured packed node using the shared public fair counts. -/
def packedNodeMeasured (counts : FairCounts) (φ ε qRound qRepair : V) (T : ℕ) :
    MeasuredNodeCall (Ret V) V n m :=
  fun {a _ _} d =>
    let plan := measuredPackedProvidersPlan d counts ε qRound qRepair
    nodeCoreMeasured d.geometry.graph d.geometry.cap d.geometry.labels
      (fun w => decide (w.val < a)) φ ε T plan

-- Sketch: Erasing each measured callback leaves the original
-- concrete packed node and its original fixed-family providers.
theorem packedNodeMeasured_value_at (counts : FairCounts) (φ ε qRound qRepair : V) (T : ℕ)
    {a k l : ℕ} (d : Data V n m a k l) :
    Charged.value <$> packedNodeMeasured counts φ ε qRound qRepair T d =
      concreteNode φ ε T (providersFromCounts counts ε qRound qRepair) d := by
  unfold packedNodeMeasured concreteNode
  rw [nodeCoreMeasured_value]
  let plan := measuredPackedProvidersPlan d counts ε qRound qRepair
  let calls := providersFromCounts counts ε qRound qRepair d
  have h : (plan.value.1.erase, plan.value.2.erase) = calls :=
    measuredPackedProvidersPlan_value d counts ε qRound qRepair
  change nodeCore d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < a)) φ ε T plan.value.1.erase plan.value.2.erase =
    nodeCore d.geometry.graph d.geometry.cap d.geometry.labels
      (fun w => decide (w.val < a)) φ ε T calls.1 calls.2
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [show plan.value.1.erase = calls.1 from h1, show plan.value.2.erase = calls.2 from h2]

-- Sketch: The pointwise node erasure equality holds at each compact
-- dimension and represented data set.
theorem packedNodeMeasured_value (counts : FairCounts) (φ ε qRound qRepair : V) (T : ℕ) :
    @MeasuredNodeCall.erase V n m (Query V) (Ret V)
        (packedNodeMeasured counts φ ε qRound qRepair T) =
      @concreteNode V _ n m φ ε T (providersFromCounts counts ε qRound qRepair) := by
  funext a k l d
  exact packedNodeMeasured_value_at counts φ ε qRound qRepair T d

end BlockFlow.Impl.Level
