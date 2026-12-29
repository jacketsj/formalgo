import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderRegion
import BlockFlow.Impl.Finite.StageWords.Controller.HeaderBounds
import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutWork

/-! The physical header dispatcher measures the actual packed
payload before serializing it. Work formulas count precisely
the public powers, checked metric scan and selected branch. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: The three bounded power calls, one ceiling log and
-- one complete packed metric scan precede the actual branch.
theorem headerCost (r : VerifiedRegion Retry.flagResult) (x : HeaderFrame) :
    (runHeaderRegion r).plan.cost x=
      2*((106*cutDegree (a x.1.1.1)+3286)*ell x.1.1.1)+2*bits x.1+
      2*serializerWidth (a x.1.1.1) (ell x.1.1.1) (g x.1.1.1)+clogFee (a x.1.1.1+1)+
      HeaderGuard.work (headerInput x,headerCap x.1)+17+
      (if HeaderGuard.ok (headerInput x,headerCap x.1)=1 then
        PayloadHeader.work (headerInput x)+(runRetryRegion r).plan.cost (x.1,PayloadHeader.build (headerInput x))+2
      else 1) := by
  simp only [runHeaderRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,VerifiedRegion.branch_cost,
    headerCheckRegion,headerPrepareRegion,gridPowerRegion,gridPowerPrep,alphabetPowerRegion,alphabetPowerPrep,
    headerPowerRegion,headerWidthPrep,headerPowerPrep,powerRegion,widthCost,headerAssembleRegion,headerGuardRegion,
    VerifiedRegion.action_cost,VerifiedRegion.first_cost,VerifiedRegion.ofBound_cost,headerAcceptRegion,
    headerAcceptPrep,payloadRegion,headerAcceptSwap,headerRejectRegion]
  change (1+(2*((106*cutDegree (a x.1.1.1)+3286)*ell x.1.1.1)+3)+(1+(2*bits x.1+3))+
    (1+(clogFee (a x.1.1.1+1)+2)+1+(2*serializerWidth (a x.1.1.1) (ell x.1.1.1) (g x.1.1.1)+3))+
    1+HeaderGuard.work (headerInput x,headerCap x.1))+
    (1+(if HeaderGuard.ok (headerInput x,headerCap x.1)=1 then _ else _))=_
  split
  · change _+(1+(1+PayloadHeader.work (headerInput x)+1+(runRetryRegion r).plan.cost (x.1,PayloadHeader.build (headerInput x))))=_
    omega
  · omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
