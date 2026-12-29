import BlockFlow.Impl.Finite.StageWords.Controller.ThresholdLoop
import BlockFlow.Impl.Finite.StageWords.Controller.StageRegion
import BlockFlow.Impl.Finite.StageWords.Controller.SetupMachine
import BlockFlow.Impl.Finite.StageWords.Controller.SetupWork

/-! Actual threshold setup composed with the physical stage
controller. The immutable shared tape is retained throughout. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup
open Engine Engine.FixedGrid MachineKit.Control

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

instance : Growth (fun x : Input => Static.work (staticInput x)) := by
  unfold Static.work staticInput Static.m Static.n Static.oldM
  dsimp only
  infer_instance
instance : Growth (fun x : Input => SeedFlow.work (seedInput x)) := by
  unfold SeedFlow.work seedInput SeedFlow.m SeedFlow.n SeedFlow.oldM
  dsimp only
  infer_instance

def staticFee (x : Input) := ClonePlan.work x+1+Static.work (staticInput x)
instance : Growth staticFee := by unfold staticFee; infer_instance
noncomputable def staticCode := compile_invariant_region(staticTree)
noncomputable def staticRegion : VerifiedRegion (fun x : Input => (env x,x)) :=
  VerifiedRegion.ofBound staticStage staticCode staticFee (fun x=>by
    rw [staticStage_cost]; exact Nat.add_le_add_left (Static.plan_cost _).le _)
def seedFee (z : Boundary.Env × Input) := 1+SeedFlow.work (seedInput z.2)
instance : Growth seedFee := by
  letI : Growth (fun x : Boundary.Env × Input=>SeedFlow.work (seedInput x.2)) := Growth.snd (fun x : Input=>SeedFlow.work (seedInput x))
  unfold seedFee; infer_instance
noncomputable def seedCode := compile_invariant_region(seedTree)
noncomputable def seedRegion : VerifiedRegion (fun z : Boundary.Env × Input =>
    (SeedFlow.output (seedInput z.2),z.1,H z.2)) :=
  VerifiedRegion.ofBound seedStage seedCode seedFee (fun z=>by
    rw [seedStage_cost]; exact Nat.add_le_add_left (SeedFlow.plan_cost _) _)
noncomputable def copyUpperCode := compile_moving_region(copyUpperStage.kernel)
def copyFee (z : SeedFrame) := ClonePlan.work z+1
instance : Growth copyFee := by unfold copyFee; infer_instance
noncomputable def copyRegion : VerifiedRegion (fun z : SeedFrame => (z.2.1.1.2.2.2.2.1,z)) :=
  VerifiedRegion.ofBound copyUpperStage copyUpperCode copyFee (fun _=>le_rfl)
noncomputable def completeCode := compile_invariant_region(completeTree)
def completeFee (z : List Parts × SeedFrame) :=
  1+Seed.work ((z.2.2.1.2.1,z.2.2.2,z.2.2.1.1.1.1,z.2.2.1.1.1.2.1),
      z.2.1.1,z.1,z.2.1.2)+1
instance : Growth completeFee := by unfold completeFee Seed.work Seed.n Seed.m; dsimp only; infer_instance
noncomputable def completeRegion : VerifiedRegion (fun z : List Parts × SeedFrame =>
    (z.2.2.1,Seed.output ((z.2.2.1.2.1,z.2.2.2,z.2.2.1.1.1.1,z.2.2.1.1.1.2.1),
      z.2.1.1,z.1,z.2.1.2))) :=
  VerifiedRegion.ofBound completeStage completeCode completeFee (fun z=>by
    unfold completeFee
    change 1+Seed.plan.cost _+1 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add_left (Seed.plan_cost _) _) _)

/-- Exact charged static and seed initialization. -/
noncomputable def region : VerifiedRegion output :=
  ((staticRegion.thenDo seedRegion).thenDo copyRegion).thenDo completeRegion
end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.ThresholdLoop
open Engine MachineKit.Control
noncomputable def prepRegion := verified_moving_action(prepare)
noncomputable def assembleRegion := verified_moving_action(assemble)
noncomputable def setupRegion : VerifiedRegion stageInput :=
  (prepRegion.thenDo (Setup.region.first Tail)).thenDo assembleRegion
noncomputable def region (call : ConfiguredRefine) (p : VerifiedRegion call) : VerifiedRegion (output call) :=
  setupRegion.thenDo (StageLoop.region call p)
end BlockFlow.Impl.Finite.Outer.StageWords.Controller.ThresholdLoop
