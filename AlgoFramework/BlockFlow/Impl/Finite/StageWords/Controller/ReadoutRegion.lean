import BlockFlow.Impl.Finite.StageWords.Controller.RefinePrimitiveRegions

/-! Actual accepted sparse readout with its explicit incidence
and array-preparation charge. The second region is priced on
the actual constructed sparse readout input. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Readout
open Engine Engine.Library Engine.FixedGrid MachineKit.Control

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def incidenceFee (x : Input) :=
  NaturalIncidence.Endpoint.work (n x+m x,2*m x,[])
def prepareFee (x : Input) := ClonePlan.work x.1+Split.work x.1+incidenceFee x+18*m x+3*L x+18
instance : Growth incidenceFee := by
  unfold incidenceFee NaturalIncidence.Endpoint.work n m Boundary.n Boundary.m
  dsimp only
  infer_instance
instance : Growth prepareFee := by
  letI : Growth (fun x : Input=>ClonePlan.work x.1) := Growth.fst (ClonePlan.work (A:=Boundary.Input))
  letI : Growth (fun x : Input=>Split.work x.1) := Growth.fst Split.work
  unfold prepareFee m L Boundary.m
  infer_instance

-- Sketch: One actual split, endpoint incidence, and four
-- retained row fills occur before the sparse readout itself.
theorem prepare_cost (x : Input) : prepareOwnedPlan.cost x ≤ prepareFee x := by
  have hs := Split.plan_cost x.1
  have hi := NaturalIncidence.Endpoint.plan_cost (Split.output x.1).1
  have hi' : NaturalIncidence.Endpoint.plan.cost (Split.output x.1).1 ≤ incidenceFee x := by
    unfold NaturalIncidence.work Radix.work Radix.bits NaturalIncidence.bound NaturalIncidence.radix NaturalIncidence.len at hi
    simpa only [NaturalIncidence.Endpoint.keyInput_length,NaturalIncidence.Endpoint.work,
      NaturalIncidence.Endpoint.keyInput,List.length_map,List.length_range,incidenceFee,Split.output,n,m] using hi
  change ClonePlan.work x.1+1+Split.plan.cost x.1+
    NaturalIncidence.Endpoint.plan.cost (Split.output x.1).1+
    (m x+1+(2*m x+3))+(m x+1+(2*m x+3))+
    (3*m x+1+(2*(3*m x)+3))+(L x+m x+1+(2*(L x+m x)+3))+1 ≤ _
  unfold prepareFee
  omega

noncomputable def prepareRegion : VerifiedRegion prepare :=
  VerifiedRegion.ofBound prepareOwnedPlan prepareCode prepareFee prepare_cost
noncomputable def bodyRegion : VerifiedRegion ReadoutWords.output :=
  VerifiedRegion.ofBound ReadoutWords.plan ReadoutWords.code ReadoutWords.work ReadoutWords.work_le
noncomputable def region : VerifiedRegion output := prepareRegion.thenDo bodyRegion

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Readout
