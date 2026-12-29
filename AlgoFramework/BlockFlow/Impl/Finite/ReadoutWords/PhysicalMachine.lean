import BlockFlow.Impl.Finite.ReadoutWords.PhysicalWork
import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.SourceWork
import MachineKit.WordDispatch

/-! Complete physical outer readout with its actual sparse work
meter. A polynomial input-growth envelope is used only by the
word compiler; the exposed cost keeps its sparse expansion
measure and actual radix widths. -/

namespace BlockFlow.Impl.Finite.Outer.ReadoutWords
open Engine Engine.Library Engine.Library.FlatRuns MachineKit.Control BlockFlow.Impl BlockFlow.Impl.Settings

private theorem expansion_charge (z : CutEventsWords.Input) :
    4*Expand.volume (CutEventsWords.memberInput z)+
      4*Expand.volume (CutEventsWords.candidateInput z)≤2*CutEventsWords.work z := by
  unfold CutEventsWords.work
  have hm : 3*Expand.volume (CutEventsWords.memberInput z)≤CutEventsWords.memberExpandBill z := by
    unfold CutEventsWords.memberExpandBill Expand.work
    omega
  have hc : 3*Expand.volume (CutEventsWords.candidateInput z)≤
      CutEventsWords.candidateExpandBill (z,CutEventsWords.eventQueries z) := by
    change 3*Expand.volume (CutEventsWords.candidateInput z)≤
      Expand.work (CutEventsWords.candidateInput z)+2
    unfold Expand.work
    omega
  omega

private theorem growth_bound (x : Input) :
    work x≤3*CutEventsWords.work (events x)+4*CutEventsWords.cutCount (events x)+
      CutEventsWords.vertices (events x)+CutEventsWords.edges (events x)+3*(loadDenoms x).length+
      3*(oldPrices x).length+3*(primal x).2.1.length+52 := by
  have h := expansion_charge (events x)
  unfold work
  omega

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
instance : Growth work := by
  letI : Growth (fun x : Input => CutEventsWords.work x.1) := Growth.fst CutEventsWords.work
  letI : Growth (fun x : Input =>
    3*CutEventsWords.work (events x)+4*CutEventsWords.cutCount (events x)+
      CutEventsWords.vertices (events x)+CutEventsWords.edges (events x)+3*(loadDenoms x).length+
      3*(oldPrices x).length+3*(primal x).2.1.length+52) := by
    unfold events primal loadDenoms oldPrices CutEventsWords.cutCount CutEventsWords.vertices CutEventsWords.edges
    infer_instance
  exact Growth.of_le growth_bound

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
build_word compiled from boundedSolves

end BlockFlow.Impl.Finite.Outer.ReadoutWords
