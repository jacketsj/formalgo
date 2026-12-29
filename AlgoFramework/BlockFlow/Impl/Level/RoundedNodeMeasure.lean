import BlockFlow.Impl.Level.NodeMeasure
import BlockFlow.Impl.Repair.RoundedSplitMeasure
import BlockFlow.Impl.Level.RoundedNode

/-!
# Eager measured rounded packed node

Prepare and execute the actual measured fair provider plan once,
retaining its fee along the same local leaf or sign-tape branch.
The rounded measured split uses the existing structural allowance.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair
open BlockFlow.Impl.PackedGraph

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Actual measured node, evaluating the shared provider plan once. -/
def roundedNodeCoreMeasured (G : Digraph n m) (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V)
    (plan : Charged (MeasuredFairCall V n m × MeasuredFairCall V n m)) :
    Method (Ret V) (Charged (Option (BlockFlow.Impl.Repair.SplitData n))) := do
  let done ← liftScalar (zeroWeightM G c P parent)
  let bill := plan.cost + zeroBill n m
  if done then pure ⟨none, bill⟩
  else
    let tape ← Method.ask (R := Ret V) (.signs n T)
    let out ← liftScalar (BlockFlow.Impl.Repair.roundedSplitMeasured G c P parent φ ε T round
      plan.value.1 plan.value.2 tape)
    pure ⟨out.value, bill + tapeBill n m T + out.cost⟩

-- Sketch: Erase the plan, tape, and split meters, preserving
-- the same zero-volume branch and local sign request.
theorem roundedNodeCoreMeasured_value (G : Digraph n m) (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V)
    (plan : Charged (MeasuredFairCall V n m × MeasuredFairCall V n m)) :
    Charged.value <$> roundedNodeCoreMeasured G c P parent φ ε T round plan =
      roundedNodeCore G c P parent φ ε T round plan.value.1.erase plan.value.2.erase := by
  unfold roundedNodeCoreMeasured roundedNodeCore
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => liftScalar (zeroWeightM G c P parent) >>= h)
  funext done
  cases done
  · simp only [Bool.false_eq_true, if_false, bind_assoc]
    apply congrArg (fun h => Method.ask (R := Ret V) (.signs n T) >>= h)
    funext tape
    simp only [pure_bind]
    rw [bind_pure_comp, liftScalar_map, BlockFlow.Impl.Repair.roundedSplitMeasured_value]
  · rfl

-- Sketch: The packed provider preparation is paid even on the
-- zero-volume branch; otherwise add the measured bounded split.
theorem roundedNodeCoreMeasured_work (G : Digraph n m) (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V)
    (plan : Charged (MeasuredFairCall V n m × MeasuredFairCall V n m)) (Fg Fr : ℕ)
    (hg : ∀ caps, (plan.value.1 caps).Ensures (fun out => out.cost ≤ Fg))
    (hr : ∀ caps, (plan.value.2 caps).Ensures (fun out => out.cost ≤ Fr)) :
    (roundedNodeCoreMeasured G c P parent φ ε T round plan).Ensures (fun out =>
      out.cost ≤ plan.cost + zeroBill n m + tapeBill n m T +
        BlockFlow.Impl.Repair.splitStructuralBudget n m T Fg Fr) := by
  unfold roundedNodeCoreMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro done
  cases done
  · simp only [Bool.false_eq_true, if_false, Method.ensures_bind]
    apply Method.any_reply
    intro tape
    refine ((BlockFlow.Impl.Repair.roundedSplitMeasured_work G c P parent φ ε T round
      plan.value.1 plan.value.2 tape Fg Fr hg hr).link _).weaken ?_
    intro out hout
    exact (Method.ensures_pure _ _).mpr (Nat.add_le_add_left hout _)
  · exact (Method.ensures_pure _ _).mpr (by dsimp; omega)

/-- Concrete measured packed node using the shared public fair counts. -/
def roundedPackedNodeMeasured (counts : FairCounts) (φ ε qRound qRepair : V) (T : ℕ) (round : V → Method (OpRet V) V) :
    MeasuredNodeCall (Ret V) V n m :=
  fun {a _ _} d =>
    let plan := measuredPackedProvidersPlan d counts ε qRound qRepair
    roundedNodeCoreMeasured d.geometry.graph d.geometry.cap d.geometry.labels
      (fun w => decide (w.val < a)) φ ε T round plan

-- Sketch: Erasing each measured callback leaves the original
-- concrete packed node and its original fixed-family providers.
theorem roundedPackedNodeMeasured_value_at (counts : FairCounts) (φ ε qRound qRepair : V) (T : ℕ) (round : V → Method (OpRet V) V)
    {a k l : ℕ} (d : Data V n m a k l) :
    Charged.value <$> roundedPackedNodeMeasured counts φ ε qRound qRepair T round d =
      roundedConcreteNode φ ε T round (providersFromCounts counts ε qRound qRepair) d := by
  unfold roundedPackedNodeMeasured roundedConcreteNode
  rw [roundedNodeCoreMeasured_value]
  let plan := measuredPackedProvidersPlan d counts ε qRound qRepair
  let calls := providersFromCounts counts ε qRound qRepair d
  have h : (plan.value.1.erase, plan.value.2.erase) = calls :=
    measuredPackedProvidersPlan_value d counts ε qRound qRepair
  change roundedNodeCore d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < a)) φ ε T round plan.value.1.erase plan.value.2.erase =
    roundedNodeCore d.geometry.graph d.geometry.cap d.geometry.labels
      (fun w => decide (w.val < a)) φ ε T round calls.1 calls.2
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [show plan.value.1.erase = calls.1 from h1, show plan.value.2.erase = calls.2 from h2]

-- Sketch: The pointwise node erasure equality holds at each compact
-- dimension and represented data set.
theorem roundedPackedNodeMeasured_value (counts : FairCounts) (φ ε qRound qRepair : V) (T : ℕ) (round : V → Method (OpRet V) V) :
    @MeasuredNodeCall.erase V n m (Query V) (Ret V)
        (roundedPackedNodeMeasured counts φ ε qRound qRepair T round) =
      @roundedConcreteNode V _ n m φ ε T round (providersFromCounts counts ε qRound qRepair) := by
  funext a k l d
  exact roundedPackedNodeMeasured_value_at counts φ ε qRound qRepair T round d

end BlockFlow.Impl.Level
