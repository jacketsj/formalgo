import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyRegion
import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalBill
import BlockFlow.Impl.Settings.Words.Execution.Work

/-! Actual deterministic family processing. Count limits are
computed by a fixed scalar circuit. Its cost is independent of
the returned sparse table and the actual numerical values. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: The three fixed powers take exactly their stated
-- exponents in multiplication steps. Both coefficient
-- circuits have a uniform (conservative) static allowance.
theorem countCost (x : CountData) : countRegion.plan.cost x≤ countFee := by
  simp only [countRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,countQualityRegion,
    countQualityPrep,VerifiedRegion.action_cost,VerifiedRegion.first_cost,countDegreeRegion,
    countDegreePrep,countIterationRegion,countIterationPrep,countScaleRegion,countScalePrep,countFlagRegion,
    VerifiedRegion.fixedPower,VerifiedRegion.fixedScale,VerifiedRegion.fixedPowerKeep_cost]
  have hq := VerifiedRegion.fixedScaleKeep_cost qualityCoeff ((2*x.1+50)^6)
  have hi := VerifiedRegion.fixedScaleKeep_cost iterationCoeffBase
    ((cutDegree x.1+115)^4*(24*cutDegree x.1+1106)*(qualityCoeff*(2*x.1+50)^6+1)*x.2.2.1)
  change 1+(6+1+1)+((VerifiedRegion.fixedScaleKeep qualityCoeff).plan.cost ((2*x.1+50)^6)+1)+
    (1+(4+1+1))+(1+((VerifiedRegion.fixedScaleKeep iterationCoeffBase).plan.cost
      ((cutDegree x.1+115)^4*(24*cutDegree x.1+1106)*(qualityCoeff*(2*x.1+50)^6+1)*x.2.2.1)+1))+
    (1+(24+1+1))+1≤ _
  unfold countFee
  omega

-- Sketch: The small scalar circuit uses the same retained
-- shape and trial count projections as the logical test.
theorem countFlag_ok (x : SettingsFrame) : countFlag (countData x)=1 ↔ countOK x := by
  unfold countFlag countData countOK
  dsimp only
  split <;> simp_all

-- Sketch: The actual settings stage and the separate fixed
-- count circuit run before either starting the builder or
-- returning a rejected family-local result.
theorem settingsCost (r : VerifiedRegion Retry.flagResult) (x : FamilyFrame) :
    (runSettingsRegion r).plan.cost x=
      Words.Execution.fee (settingInput x)+countRegion.plan.cost (countData (x,u x))+4+
      (if countOK (x,u x) then (runBuilderRegion r).plan.cost (x,u x)+1 else 1) := by
  simp only [runSettingsRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,settingsStageRegion,
    settingsPrep,settingsRegion,settingsFinish,VerifiedRegion.action_cost,VerifiedRegion.first_cost,
    VerifiedRegion.ofBound_cost,countPrep,VerifiedRegion.branch_cost,settingsAcceptPrep,settingsRejectRegion]
  rw [show Words.settings (settingInput x)=u x from rfl]
  by_cases h : countOK (x,u x)
  · rw [if_pos h,if_pos ((countFlag_ok _).mpr h)]
    omega
  · rw [if_neg h,if_neg (fun ht=>h ((countFlag_ok _).mp ht))]
    omega

-- Sketch: Only a present family with a valid counter enters
-- the actual deterministic setting preparation.
theorem familyCost (r : VerifiedRegion Retry.flagResult) (x : FamilyResult) :
    (afterGraphRegion r).plan.cost x=2+
      (if familyAccepted (familyCheck x) then (runSettingsRegion r).plan.cost (familyCheck x).1+1 else 1) := by
  simp only [afterGraphRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,
    familyCheckRegion,VerifiedRegion.action_cost,VerifiedRegion.branch_cost,familyAcceptRegion,
    familyAcceptPrep,familyRejectRegion]
  split <;> omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
