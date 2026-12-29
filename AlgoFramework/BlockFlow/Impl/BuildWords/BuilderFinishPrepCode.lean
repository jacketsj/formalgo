import BlockFlow.Impl.BuildWords.BuilderStorage
import MachineKit.Retain
import MachineKit.MobileGrowth

/-! Checked preparation boundaries for resource propagation. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Each preparation retains the sparse tables and coefficient results.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

noncomputable def retainedStoreTree : InvariantProgram storePlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain RecordStorage.code RecordStorage.tree (StoreSaved × Coefficients))
noncomputable def storeCode := compile_invariant_region(retainedStoreTree)

def prefixPrepare : Algorithm (fun z : Stored => (prefixInput z,z.2.1.2.1,z.2.1.2.2.1,z.2.1.2.2.2,z.2.2)) :=
  Algorithm.act _
noncomputable def prefixInputCode := compile_invariant_region
  (InvariantProgram.infer prefixPrepare.kernel)
noncomputable def retainedPrefixTree : InvariantProgram prefixPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain StoragePrefix.code StoragePrefix.tree PrefixSaved)
noncomputable def prefixStageCode := compile_invariant_region(retainedPrefixTree)

def payloadPrepare : Algorithm (fun z : Prefixed => (payloadInput z,payloadFlag z)) :=
  Algorithm.act _
noncomputable def payloadInputCode := compile_invariant_region
  (InvariantProgram.infer payloadPrepare.kernel)

end BlockFlow.Impl.BuildWords.BuilderFrame
