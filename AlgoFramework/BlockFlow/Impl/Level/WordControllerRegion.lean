import BlockFlow.Impl.Level.WordVisitRegion
import BlockFlow.Impl.Level.WordControllerGrowth
import BlockFlow.Impl.Level.WordOutputShape
import MachineKit.VerifiedWord
import MachineKit.BranchAfter

/-! # Certified depth-first level traversal with a node callback

All tape, visit and graph movement is included in the same
kernel. The callback supplies its cost, a resident implementation,
and a proof that tape consumption fits the level's reservation.
-/

namespace BlockFlow.Impl.Level.WordController
open Engine MachineKit.Control

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

noncomputable def leafCode := compile_invariant_region(leafTree)
noncomputable def splitCode := compile_invariant_region(splitTree)
noncomputable def restoreCode := compile_moving_region((Kernel.act restore))
noncomputable def endCode := compile_moving_region((Kernel.act finish))
noncomputable def failedProbe := compile_checked_probe(failed)
def emptyFrame (f : WordArena.Frame) := WordArena.depth f = 0 ∨ WordArena.len f = 0
noncomputable def leafProbe :=
  compile_checked_probe(fun z : WordArena.Frame × State => emptyFrame z.1)
noncomputable def readFrameCode :=
  compile_moving_region((Kernel.act (KernelRegion.fetch frame)))
noncomputable def dropFrameCode :=
  compile_moving_region((Kernel.act (Prod.snd : WordArena.Frame × State → State)))
noncomputable def moreProbe := compile_checked_probe(Countdown.more fuel flag)

noncomputable def visitEnd : KernelRegion visitFinishPlan.kernel :=
  .branch failedProbe ((KernelRegion.ofMobile restoreCode).thenDo (.ofMobile leafCode))
    (.ofMobile splitCode)

variable {node : WordVisit.NodeInput → WordVisit.NodeOutput}

noncomputable def stepRegion (p : Algorithm node) (c : KernelRegion p.kernel) :
    KernelRegion (stepPlan p).kernel :=
  let visit := (KernelRegion.ofMobile visitPrepareCode).thenDo
    ((WordVisit.implementation p c).first VisitedSaved)
  .branchAfter frame emptyFrame (.ofMobile readFrameCode) leafProbe
    (.ofMobile dropFrameCode) (.ofMobile leafCode)
    (((KernelRegion.ofMobile takeCode).thenDo visit).thenDo visitEnd)

noncomputable def implementation (p : Algorithm node) (c : KernelRegion p.kernel)
    (hn : WordVisit.NodeLive node) : KernelRegion (plan p).kernel :=
  let body := (stepRegion p c).expand (Countdown.expand (stepPlan p) (step_price p))
  let loop := KernelRegion.loop moreProbe body (bound hn p)
  ((KernelRegion.ofMobile initCode).thenDo loop).thenDo (.ofMobile endCode)

noncomputable def region (r : VerifiedRegion node) (hn : WordVisit.NodeLive node) :
    VerifiedRegion (output node) := by
  letI := r.growth
  exact (implementation r.plan (.ofMobile r.code) hn).verified
    (work r.plan) (growth hn r.plan) (solves r.plan)

theorem compiled (r : VerifiedRegion node) (hn : WordVisit.NodeLive node) :
    ∃ C : Nat, (Formalgo.tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : Input) (y : Output) => y = output node x⟩
      (fun x => C * total (work r.plan) x) :=
  (region r hn).word

end BlockFlow.Impl.Level.WordController
