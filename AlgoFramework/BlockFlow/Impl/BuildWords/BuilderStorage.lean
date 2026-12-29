import BlockFlow.Impl.BuildWords.BuilderColumns
import BlockFlow.Impl.BuildWords.BuilderCoefficients
import BlockFlow.Impl.BuildWords.PayloadProjectionWord

/-! Close the shared record index tables and compute all actual
column prefixes before projecting the existing raw serializer input.
Only scalar flags and retained coefficient/offset tables pass
through the cached storage calls. The original full frame has already
been released. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

abbrev FinishIn := RecordsOut × Coefficients
abbrev Stored := RecordStorage.Output × StoreSaved × Coefficients

def storeStage (z : FinishIn) : Stored :=
  (RecordStorage.output z.1.1,z.1.2,z.2)
def storePlan : Algorithm storeStage :=
  (RecordStorage.plan.first (StoreSaved × Coefficients)).prepare
    (fun z : FinishIn => (z.1.1,z.1.2,z.2))

abbrev PrefixSaved := Nat × List NormalizeBatch.Result × List Nat × Coefficients
abbrev Prefixed := StoragePrefix.Output × PrefixSaved
def prefixInput (z : Stored) : StoragePrefix.Input := (z.2.1.1,z.1)
def prefixStage (z : Stored) : Prefixed :=
  (StoragePrefix.output (prefixInput z),z.2.1.2.1,z.2.1.2.2.1,z.2.1.2.2.2,z.2.2)
def prefixPlan : Algorithm prefixStage :=
  (StoragePrefix.plan.first PrefixSaved).prepare
    (fun z => (prefixInput z,z.2.1.2.1,z.2.1.2.2.1,z.2.1.2.2.2,z.2.2))

def payloadInput (z : Prefixed) : PayloadProjection.Input :=
  (z.1,z.2.2.1,z.2.2.2.2.2,z.2.2.2.1)
def payloadFlag (z : Prefixed) := min z.2.1 z.2.2.2.2.1

def payloadStage (z : Prefixed) : PayloadProjection.Output :=
  let r := PayloadProjection.output (payloadInput z)
  (min (payloadFlag z) r.1,r.2)
def payloadPlan : Algorithm payloadStage :=
  ((PayloadProjection.plan.first Nat).prepare (fun z => (payloadInput z,payloadFlag z))).map
    (fun z => (min z.2 z.1.1,z.1.2))

def finishStage (z : FinishIn) := payloadStage (prefixStage (storeStage z))
def finishPlan : Algorithm finishStage := (storePlan.thenDo prefixPlan).thenDo payloadPlan

def finishWork (z : FinishIn) :=
  RecordStorage.work z.1.1+StoragePrefix.work (prefixInput (storeStage z))+
    PayloadProjection.work (payloadInput (prefixStage (storeStage z)))+4

theorem finishPlan_cost (z : FinishIn) : finishPlan.cost z≤finishWork z := by
  have h₁ := RecordStorage.plan_cost z.1.1
  have h₂ := StoragePrefix.plan_cost (prefixInput (storeStage z))
  have h₃ := PayloadProjection.plan_cost (payloadInput (prefixStage (storeStage z)))
  change 1+RecordStorage.plan.cost z.1.1+(1+StoragePrefix.plan.cost (prefixInput (storeStage z)))+
    (1+PayloadProjection.plan.cost (payloadInput (prefixStage (storeStage z)))+1)≤_
  unfold finishWork
  omega

-- Retained products contain the complete sparse tables.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def storeTree : InvariantProgram storePlan.kernel :=
  .thenDo (.infer _) (RecordStorage.cachedTree.first (StoreSaved × Coefficients))
noncomputable def prefixTree : InvariantProgram prefixPlan.kernel :=
  .thenDo (.infer _) (StoragePrefix.cachedTree.first PrefixSaved)
noncomputable def payloadTree : InvariantProgram payloadPlan.kernel :=
  .thenDo (.thenDo (.infer _) (PayloadProjection.cachedTree.first Nat)) (.infer _)
noncomputable def finishTree : InvariantProgram finishPlan.kernel :=
  .thenDo (.thenDo storeTree prefixTree) payloadTree

end BlockFlow.Impl.BuildWords.BuilderFrame
