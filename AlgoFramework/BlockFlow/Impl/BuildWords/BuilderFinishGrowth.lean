import BlockFlow.Impl.BuildWords.BuilderFinishPrepCode

/-! Resource propagation through the checked stable sort, reset sum,
and final raw projection. The physical record and prefix lengths
determine the actual prices. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Resolve the concrete tuple and packed row representations.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

private instance : Growth prefixPrepare.cost := by
  change Growth (fun _ : Stored => 1)
  infer_instance

private instance : Growth payloadPrepare.cost := by
  change Growth (fun _ : Prefixed => 1)
  infer_instance

private instance : Growth (fun z : Stored => StoragePrefix.work (prefixInput z)) := by
  letI : Growth (fun z : StoragePrefix.Input × PrefixSaved => StoragePrefix.work z.1) :=
    Growth.fst StoragePrefix.work
  exact prefixInputCode.nextGrowth prefixPrepare.correct
    (fun z : StoragePrefix.Input × PrefixSaved => StoragePrefix.work z.1)

private instance : Growth (fun z : Prefixed => PayloadProjection.work (payloadInput z)) := by
  letI : Growth (fun z : PayloadProjection.Input × Nat => PayloadProjection.work z.1) :=
    Growth.fst PayloadProjection.work
  exact payloadInputCode.nextGrowth payloadPrepare.correct
    (fun z : PayloadProjection.Input × Nat => PayloadProjection.work z.1)

private instance : Growth (fun z : FinishIn => RecordStorage.work z.1.1) := by
  letI : Growth (fun z : RecordsOut => RecordStorage.work z.1) := Growth.fst RecordStorage.work
  exact Growth.fst (fun z : RecordsOut => RecordStorage.work z.1)

private instance : Growth storePlan.cost := by
  letI : Growth (fun z : FinishIn => RecordStorage.work z.1.1+1) :=
    Growth.add (f := fun z : FinishIn => RecordStorage.work z.1.1) (g := fun _ => 1)
  apply Growth.of_le (g := fun z : FinishIn => RecordStorage.work z.1.1+1)
  intro z
  change 1+RecordStorage.plan.cost z.1.1≤_
  have h := RecordStorage.plan_cost z.1.1
  omega

private instance : Growth prefixPlan.cost := by
  letI : Growth (fun z : Stored => StoragePrefix.work (prefixInput z)+1) :=
    Growth.add (f := fun z : Stored => StoragePrefix.work (prefixInput z)) (g := fun _ => 1)
  apply Growth.of_le (g := fun z : Stored => StoragePrefix.work (prefixInput z)+1)
  intro z
  change 1+StoragePrefix.plan.cost (prefixInput z)≤_
  have h := StoragePrefix.plan_cost (prefixInput z)
  omega

instance finishWorkGrowth : Growth finishWork := by
  letI : Growth (fun z : FinishIn => StoragePrefix.work (prefixInput (storeStage z))) :=
    storeCode.nextGrowth storePlan.correct (fun z : Stored => StoragePrefix.work (prefixInput z))
  letI : Growth (fun z : Stored => PayloadProjection.work (payloadInput (prefixStage z))) :=
    prefixStageCode.nextGrowth prefixPlan.correct (fun z : Prefixed => PayloadProjection.work (payloadInput z))
  letI : Growth (fun z : FinishIn => PayloadProjection.work (payloadInput (prefixStage (storeStage z)))) :=
    storeCode.nextGrowth storePlan.correct (fun z : Stored => PayloadProjection.work (payloadInput (prefixStage z)))
  unfold finishWork
  infer_instance

end BlockFlow.Impl.BuildWords.BuilderFrame
