import BlockFlow.Impl.BuildWords.BuilderProgramCode
import BlockFlow.Impl.BuildWords.BuilderResidualGrowth
import BlockFlow.Impl.BuildWords.BuilderCoefficientGrowth
import BlockFlow.Impl.BuildWords.BuilderCutGrowth
import BlockFlow.Impl.BuildWords.BuilderColumnGrowth
import BlockFlow.Impl.BuildWords.BuilderFinishGrowth

/-! Compose checked mobile regions' polynomial output envelopes for
the full builder word-size selector. All actual intermediate-state
charges remain visible in BuilderFrame.work. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Resolve the concrete tuple and packed row representations.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

set_option maxHeartbeats 12000000 in
-- The preparation proof retains the already checked residual and coefficient regions.
noncomputable def prepareCode := compile_invariant_region(prepareTree)

set_option maxHeartbeats 12000000 in
-- Reuse the already compiled cut, column, and record regions.
noncomputable def recordsCode := compile_invariant_region(recordsTree)

private instance : Growth preparePlan.cost := by
  letI : Growth (fun x : Input => residualWork x+coefficientWork x) := Growth.add
  letI : Growth (fun x : Input => residualWork x+coefficientWork x+1) := Growth.add
  apply Growth.of_le (g := fun x : Input => residualWork x+coefficientWork x+1)
  intro x
  rw [preparePlan_cost]
  have hr := residualPlan_cost x
  have hc := coefficientPlan_cost x
  omega

private instance : Growth (fun z : ResidualIn => columnWork (cutStage z)) :=
  cutCode.nextGrowth (cutPlan.correct.bound cutPlan_cost) columnWork

private instance : Growth (fun z : CutOut => recordWork (columnStage z)) :=
  columnCode.nextGrowth (columnPlan.correct.bound columnPlan_cost) recordWork

private instance : Growth (fun z : ResidualIn => recordWork (columnStage (cutStage z))) :=
  cutCode.nextGrowth (cutPlan.correct.bound cutPlan_cost) (fun z => recordWork (columnStage z))

private instance : Growth (fun z : Prepared => cutWork z.1) := Growth.fst cutWork
private instance : Growth (fun z : Prepared => columnWork (cutStage z.1)) :=
  Growth.fst (fun z => columnWork (cutStage z))
private instance : Growth (fun z : Prepared => recordWork (columnStage (cutStage z.1))) :=
  Growth.fst (fun z => recordWork (columnStage (cutStage z)))

private instance : Growth recordsPlan.cost := by
  apply Growth.of_le (g := fun z : Prepared => cutWork z.1+columnWork (cutStage z.1)+
    recordWork (columnStage (cutStage z.1)))
  intro z
  rw [recordsPlan_cost]
  have hc := cutPlan_cost z.1
  have hn := columnPlan_cost (cutStage z.1)
  have hr := recordPlan_cost (columnStage (cutStage z.1))
  omega

instance workGrowth : Growth work := by
  letI : Growth (fun x : Input => cutWork (prepare x).1) :=
    prepareCode.nextGrowth preparePlan.correct (fun z : Prepared => cutWork z.1)
  letI : Growth (fun x : Input => columnWork (cutStage (prepare x).1)) :=
    prepareCode.nextGrowth preparePlan.correct (fun z : Prepared => columnWork (cutStage z.1))
  letI : Growth (fun x : Input => recordWork (columnStage (cutStage (prepare x).1))) :=
    prepareCode.nextGrowth preparePlan.correct (fun z : Prepared => recordWork (columnStage (cutStage z.1)))
  letI : Growth (fun z : Prepared => finishWork (records z)) :=
    recordsCode.nextGrowth recordsPlan.correct finishWork
  letI : Growth (fun x : Input => finishWork (records (prepare x))) :=
    prepareCode.nextGrowth preparePlan.correct (fun z : Prepared => finishWork (records z))
  unfold work
  infer_instance

attribute [charge_atom] work

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.BuilderFrame
