import BlockFlow.Impl.BuildWords.BuilderResidualPrepCode
import BlockFlow.Impl.BuildWords.BuilderCoefficientsCode

/-! Word-cap growth through the checked coefficient preparation and
guarded denominator. -/
namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Resolve the concrete tuple and packed row representations.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

private instance : Growth denomPrepare.cost := by change Growth (fun _ : Input => 1); infer_instance
private instance : Growth (fun x : Input => Guard.work (denomInput x)) := by
  letI : Growth (fun z : Guard.Input × Input => Guard.work z.1) := Growth.fst Guard.work
  exact denomInputCode.nextGrowth denomPrepare.correct (fun z : Guard.Input × Input => Guard.work z.1)

private instance : Growth denomPlan.cost := by
  letI : Growth (fun x : Input => 1+Guard.work (denomInput x)) := Growth.add
  letI : Growth (fun x : Input => 1+Guard.work (denomInput x)+1) := Growth.add
  apply Growth.of_le (g := fun x : Input => 1+Guard.work (denomInput x)+1)
  intro x
  change 1+Guard.plan.cost (denomInput x)+1≤_
  exact Nat.add_le_add_right (Nat.add_le_add_left (Guard.plan_cost _) 1) 1

private instance : Growth coefPrepare.cost := by
  change Growth (fun z : Input × Service.Reply => N z.1+1+(2*N z.1+3)+1)
  unfold N m groups
  infer_instance

private instance : Growth (fun z : Input × Service.Reply => CoefficientBatch.work (coefInput z)) := by
  letI : Growth (fun z : CoefficientBatch.Env × CoefSaved => CoefficientBatch.work z.1) :=
    Growth.fst CoefficientBatch.work
  exact coefficientPrepCode.nextGrowth coefPrepare.correct
    (fun z : CoefficientBatch.Env × CoefSaved => CoefficientBatch.work z.1)

instance coefficientWorkGrowth : Growth coefficientWork := by
  letI : Growth (fun x : Input => CoefficientBatch.work (coefInput (denomStage x))) :=
    denomStageCode.nextGrowth denomPlan.correct (fun z : Input × Service.Reply => CoefficientBatch.work (coefInput z))
  unfold coefficientWork
  unfold N m groups
  infer_instance

end BlockFlow.Impl.BuildWords.BuilderFrame
