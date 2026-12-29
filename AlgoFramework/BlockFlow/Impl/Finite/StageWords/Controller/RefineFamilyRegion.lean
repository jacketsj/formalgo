import BlockFlow.Impl.Finite.StageWords.Controller.RefineBuilderRegion
import BlockFlow.Impl.Finite.StageWords.Controller.RefineCountRegion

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

noncomputable def countPrep := verified_moving_action(fun x : SettingsFrame=>(countData x,x))
abbrev CountFrame := ℕ × SettingsFrame
noncomputable def settingsAcceptPrep := verified_moving_action(fun z : CountFrame=>z.2)
noncomputable def settingsRejectRegion := verified_moving_action(fun z : CountFrame=>failed z.2.1.1.2)
noncomputable def settingsProbe := compile_checked_probe(fun z : CountFrame=>z.1=1)
attribute [local irreducible] runBuilder u
noncomputable def runSettingsRegion (r : VerifiedRegion Retry.flagResult) : VerifiedRegion runSettings :=
  (((settingsStageRegion.thenDo countPrep).thenDo (countRegion.first SettingsFrame)).thenDo
    (VerifiedRegion.branch (fun z : CountFrame=>z.1=1) settingsProbe
      (settingsAcceptPrep.thenDo (runBuilderRegion r)) settingsRejectRegion)).congr
    (fun x=>by unfold runSettings countFlag countData countOK u; dsimp only; split_ifs <;> simp_all)

noncomputable def familyCheckRegion := verified_moving_action(familyCheck)
noncomputable def familyAcceptPrep := verified_moving_action(fun z : FamilyCheck=>z.1)
noncomputable def familyAcceptRegion (r : VerifiedRegion Retry.flagResult) := familyAcceptPrep.thenDo (runSettingsRegion r)
noncomputable def familyRejectRegion := verified_moving_action(fun z : FamilyCheck=>failed z.1.1.2)
noncomputable def familyProbe := compile_checked_probe(familyAccepted)
/-- Completed graph reply followed by actual guarded numerical
work on the returned family. -/
noncomputable def afterGraphRegion (r : VerifiedRegion Retry.flagResult) : VerifiedRegion (fun z : FamilyResult=>afterGraph z.1 z.2) :=
  (familyCheckRegion.thenDo (VerifiedRegion.branch familyAccepted familyProbe (familyAcceptRegion r) familyRejectRegion)).congr
    (fun _=>rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
