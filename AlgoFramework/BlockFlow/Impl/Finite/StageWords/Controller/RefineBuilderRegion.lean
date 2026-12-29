import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderRegion
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameRegion

/-! Actual family-to-numerical service. The public integer
settings are computed on the actual family shape, then the
sparse raw builder, header and retry execute only after the
corresponding count and validity guards. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.BuildWords BlockFlow.Impl.Settings

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def sparseBuilderRegion : VerifiedRegion BuilderFrame.output :=
  VerifiedRegion.ofBound BuilderFrame.plan BuilderFrame.code BuilderFrame.work BuilderFrame.plan_cost

/-- The builder owns a copy of the current boundary arrays and
family table. Its retained source point keeps the original
tape and settings without copying them. -/
abbrev CSR := List ℕ × List ℕ
abbrev BuilderKeep := Config × (List ℕ × ℕ) × CSR × Words.Output
noncomputable def csrCloneCode := compile_moving_region((ClonePlan.plan CSR).kernel)
noncomputable def csrCloneRegion : VerifiedRegion (fun x : CSR=>(x,x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan CSR) csrCloneCode ClonePlan.work (fun _=>le_rfl)
noncomputable def builderBoundaryPrep := verified_moving_action(fun x : SettingsFrame=>
  (x.1.1.2.1,x.1.1.1,x.1.1.2.2,x.1.2,x.2))
abbrev BuilderCSRKeep := (Boundary.Input × Boundary.Input) × Config × (List ℕ × ℕ) × Words.Output
noncomputable def builderCSRPrep := verified_moving_action(fun z : (Boundary.Input × Boundary.Input) × BuilderKeep=>
  (z.2.2.2.1,z.1,z.2.1,z.2.2.1,z.2.2.2.2))
noncomputable def builderCopyFinish := verified_moving_action(fun z : (CSR × CSR) × BuilderCSRKeep=>
  ((z.2.1.1,(z.2.2.1.2.2,Words.alpha z.2.2.2.2.1,Words.h z.2.2.2.2.1),z.1.1),
    ((z.2.2.1,(z.2.1.2,z.2.2.2.1)),z.1.2),z.2.2.2.2))
noncomputable def builderCopyRegion : VerifiedRegion (fun x : SettingsFrame=>(frameInput x,x)) :=
  ((((builderBoundaryPrep.thenDo (boundaryCloneRegion.first BuilderKeep)).thenDo builderCSRPrep).thenDo
    (csrCloneRegion.first BuilderCSRKeep)).thenDo builderCopyFinish).congr (fun _=>rfl)
noncomputable def builderRegion := (builderCopyRegion.thenDo (Frame.region.first SettingsFrame)).thenDo
  (sparseBuilderRegion.first SettingsFrame)
noncomputable def builderAcceptPrep := verified_moving_action(fun z : BuilderResult=>(z.2,z.1.2))
noncomputable def builderAcceptRegion (r : VerifiedRegion Retry.flagResult) := builderAcceptPrep.thenDo (runHeaderRegion r)
noncomputable def builderRejectRegion := verified_moving_action(fun z : BuilderResult=>failed z.2.1.1.2)
noncomputable def builderProbe := compile_checked_probe(fun z : BuilderResult=>z.1.1=1)
attribute [local irreducible] BuilderFrame.output Frame.output runHeader
noncomputable def runBuilderRegion (r : VerifiedRegion Retry.flagResult) : VerifiedRegion runBuilder :=
  (builderRegion.thenDo (VerifiedRegion.branch (fun z : BuilderResult=>z.1.1=1) builderProbe (builderAcceptRegion r) builderRejectRegion)).congr
    (fun _=>by unfold runBuilder; rfl)

noncomputable def settingsPrep := verified_moving_action(fun x : FamilyFrame=>(settingInput x,x))
noncomputable def settingsRegion : VerifiedRegion Words.settings :=
  VerifiedRegion.ofBound Words.Execution.plan Words.Execution.code Words.Execution.fee Words.Execution.plan_cost
noncomputable def settingsFinish := verified_moving_action(fun z : Words.Output × FamilyFrame=>(z.2,z.1))
noncomputable def settingsStageRegion := (settingsPrep.thenDo (settingsRegion.first FamilyFrame)).thenDo settingsFinish

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
