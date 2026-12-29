import BlockFlow.Impl.Finite.StageWords.Controller.Setup

/-! Actual structural work of complete finite threshold setup. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup
open Engine MachineKit.Control

-- Sketch: Each region retains its caller-owned frame with the
-- stated projection/assembly actions and explicitly charged copy.
theorem staticStage_cost (x : Input) : staticStage.cost x=
    ClonePlan.work x+1+Static.plan.cost (staticInput x) := by
  change ClonePlan.work x+(1+Static.plan.cost (staticInput x))=_
  omega

theorem seedStage_cost (z : Boundary.Env × Input) : seedStage.cost z=
    1+SeedFlow.plan.cost (seedInput z.2) := rfl

theorem copyUpperStage_cost (z : SeedFrame) : copyUpperStage.cost z=ClonePlan.work z+1 := rfl

theorem completeStage_cost (x : Input) :
    completeStage.cost ((env x).1.2.2.2.2.1,SeedFlow.output (seedInput x),env x,H x)=
      1+Seed.plan.cost (pointInput x)+1 := rfl

set_option maxHeartbeats 4000000 in
-- The region cost equation unfolds only the four sequential
-- kernel connections, leaving all source functions named.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  change staticStage.cost x+seedStage.cost (env x,x)+
    copyUpperStage.cost (SeedFlow.output (seedInput x),env x,H x)+
    completeStage.cost ((env x).1.2.2.2.2.1,SeedFlow.output (seedInput x),env x,H x)≤_
  rw [staticStage_cost,seedStage_cost,copyUpperStage_cost,completeStage_cost]
  dsimp only
  have hs := Static.plan_cost (staticInput x)
  have hf := SeedFlow.plan_cost (seedInput x)
  have hp := Seed.plan_cost (pointInput x)
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup
