import BlockFlow.Impl.Finite.StageWords.Controller.RefinePrimitiveRegions
import MachineKit.FixedPolynomialRegion
import MachineKit.FixedPolynomialWork

/-! Actual family-to-numerical service. The public integer
settings are computed on the actual family shape, then the
sparse raw builder, header and retry execute only after the
corresponding count and validity guards. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.BuildWords BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

/-- Compute the two public count limits in a fixed scalar
frame. This keeps the large retained point arrays out of
lowering the public polynomial arithmetic expression. -/
abbrev CountData := ℕ × ℕ × ℕ × ℕ × ℕ
def countData (x : SettingsFrame) : CountData := (a x.1.1,ell x.1.1,n x.1.1+m x.1.1,iters x,bits x)
def countFlag (x : CountData) : ℕ :=
  if x.2.2.2.1≤ iterationCap x.1 x.2.1 x.2.2.1 ∧
    x.2.2.2.2≤ digitCap x.1 x.2.1 then 1 else 0
-- The two static coefficients are constructed by binary
-- doubling at proof time. The actual public degree and
-- scale powers each have a fixed number of charged steps.
def qualityCoeff : ℕ := 256*3234816*360*829440^6*37^17
def iterationCoeffBase : ℕ := 20000*220000*1244*8*113^2
noncomputable def countQualityPrep := verified_moving_action(fun x : CountData=>(2*x.1+50,x))
noncomputable def countQualityRegion := (countQualityPrep.thenDo ((VerifiedRegion.fixedPower 6).first CountData)).thenDo
  ((VerifiedRegion.fixedScale qualityCoeff).first CountData)
abbrev QualityCount := ℕ × CountData
noncomputable def countDegreePrep := verified_moving_action(fun z : QualityCount=>(cutDegree z.2.1+115,z))
noncomputable def countDegreeRegion := countDegreePrep.thenDo ((VerifiedRegion.fixedPower 4).first QualityCount)
noncomputable def countIterationPrep := verified_moving_action(fun z : ℕ × QualityCount=>
  (z.1*(24*cutDegree z.2.2.1+1106)*(z.2.1+1)*z.2.2.2.2.1,z.2.2))
noncomputable def countIterationRegion := countIterationPrep.thenDo ((VerifiedRegion.fixedScale iterationCoeffBase).first CountData)
abbrev IterationCount := ℕ × CountData
noncomputable def countScalePrep := verified_moving_action(fun z : IterationCount=>(z.2.2.1,z))
noncomputable def countScaleRegion := countScalePrep.thenDo ((VerifiedRegion.fixedPower 24).first IterationCount)
noncomputable def countFlagRegion := verified_moving_action(fun z : ℕ × IterationCount=>
  if z.2.2.2.2.2.1≤ z.1*z.2.1 ∧ z.2.2.2.2.2.2≤(34*cutDegree z.2.2.1+1272)*z.2.2.2.1 then 1 else 0)
-- Sketch: The actual fixed polynomial computes precisely the
-- same public natural iteration and digit caps.
noncomputable def countRegion : VerifiedRegion countFlag :=
  ((((countQualityRegion.thenDo countDegreeRegion).thenDo countIterationRegion).thenDo countScaleRegion).thenDo
    countFlagRegion).congr (fun x=>by
      unfold countFlag iterationCap iterationCoeffNat qualityFactor qualityCoeff iterationCoeffBase digitCap
      dsimp only
      rw [show x.2.1^24*(20000*220000*1244*8*113^2*((cutDegree x.1+115)^4*(24*cutDegree x.1+1106)*
          (256*3234816*360*829440^6*37^17*(2*x.1+50)^6+1)*x.2.2.1))=
        20000*220000*1244*8*(cutDegree x.1+115)^4*(24*cutDegree x.1+1106)*113^2*
          (256*3234816*360*829440^6*(2*x.1+50)^6*37^17+1)*x.2.2.1*x.2.1^24 by ring])

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
