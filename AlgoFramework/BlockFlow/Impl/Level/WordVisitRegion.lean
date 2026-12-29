import BlockFlow.Impl.Level.WordVisitGrowth
import MachineKit.KernelRegion

/-! # Retain the physical parent while a compiled node runs

The sparse packer, local node and continuation own independent
compiled regions. No source code of the callback is inspected.
-/

namespace BlockFlow.Impl.Level.WordVisit
open Engine MachineKit.Control

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

noncomputable def endCode := compile_moving_region((Kernel.act finish))

variable {node : NodeInput → NodeOutput}

noncomputable def implementation (p : Algorithm node) (c : KernelRegion p.kernel) :
    KernelRegion (plan p).kernel :=
  (KernelRegion.ofMobile packCode).thenDo
    (((KernelRegion.ofMobile localPrepareCode).thenDo (c.first Saved)).thenDo
      (KernelRegion.ofMobile endCode))

noncomputable def region (r : VerifiedRegion node) : VerifiedRegion (output node) := by
  letI := r.growth
  exact (implementation r.plan (.ofMobile r.code)).verified (work r.plan)
    (growth r.plan) (solves r.plan)

end BlockFlow.Impl.Level.WordVisit
