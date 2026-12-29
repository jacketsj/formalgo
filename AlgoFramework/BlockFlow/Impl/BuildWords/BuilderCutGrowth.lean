import BlockFlow.Impl.BuildWords.BuilderCutPrepCode
import BlockFlow.Impl.BuildWords.BuilderCutsCode

/-! Polynomial envelopes for cut preparation and the three checked
cut phases. Growth is propagated through the machine-verified
preparations and crossing output, including on malformed frame data. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Resolve the concrete tuple and packed row representations.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

instance topologyWorkGrowth : Growth topologyWork := by
  unfold topologyWork incidence cutMembers m
  infer_instance

private theorem numeratorPrepare_cost (z : ResidualIn) :
    numeratorPrepare.cost z=topologyWork z.1 := by
  unfold numeratorPrepare
  simp only [Algorithm.thenDo,Algorithm.map,Algorithm.act,Algorithm.fillRows,Algorithm.projectRows_cost]
  unfold topologyWork
  omega

private theorem crossingPrepare_cost (x : Input) :
    crossingPrepare.cost x=topologyWork x := by
  unfold crossingPrepare
  simp only [Algorithm.thenDo,Algorithm.map,Algorithm.act,Algorithm.fillRows,Algorithm.projectRows_cost]
  unfold topologyWork
  omega

private instance : Growth numeratorPrepare.cost := by
  letI : Growth (fun z : ResidualIn => topologyWork z.1) := Growth.fst topologyWork
  exact Growth.of_le (g := fun z : ResidualIn => topologyWork z.1) (fun z => (numeratorPrepare_cost z).le)

private instance : Growth crossingPrepare.cost :=
  Growth.of_le (g := topologyWork) (fun x => (crossingPrepare_cost x).le)

private instance : Growth widthPrepare.cost := by
  change Growth (fun z : Input × CSR => 2*m z.1+1+(2*(2*m z.1)+3)+1)
  unfold m
  infer_instance

instance numeratorWorkGrowth : Growth numeratorWork := by
  letI : Growth (fun z : CutNumeratorBatch.Input × NumSaved => CutNumeratorBatch.work z.1) :=
    Growth.fst CutNumeratorBatch.work
  letI : Growth (fun z : ResidualIn => CutNumeratorBatch.work (numeratorInput z)) :=
    numeratorPrepCode.nextGrowth numeratorPrepare.correct
      (fun z : CutNumeratorBatch.Input × NumSaved => CutNumeratorBatch.work z.1)
  letI : Growth (fun z : ResidualIn => topologyWork z.1) := Growth.fst topologyWork
  unfold numeratorWork
  infer_instance

instance crossingWorkGrowth : Growth crossingWork := by
  letI : Growth (fun z : CutCrossingWord.Input × Input => CutCrossingWord.work z.1) :=
    Growth.fst CutCrossingWord.work
  letI : Growth (fun z : Input => CutCrossingWord.work (crossingInput z)) :=
    crossingPrepCode.nextGrowth crossingPrepare.correct
      (fun z : CutCrossingWord.Input × Input => CutCrossingWord.work z.1)
  unfold crossingWork
  infer_instance

instance widthWorkGrowth : Growth widthWork := by
  letI : Growth (fun z : CutWidthBatch.Input × Input => CutWidthBatch.work z.1) :=
    Growth.fst CutWidthBatch.work
  letI : Growth (fun z : Input × CSR => CutWidthBatch.work (widthInput z)) :=
    widthPrepCode.nextGrowth widthPrepare.correct
      (fun z : CutWidthBatch.Input × Input => CutWidthBatch.work z.1)
  unfold widthWork m
  infer_instance

instance cutWorkGrowth : Growth cutWork := by
  letI : Growth (fun x : Input => widthWork (crossingStage x)) :=
    crossingCode.nextGrowth (crossingPlan.correct.bound crossingPlan_cost) widthWork
  letI : Growth (fun z : ResidualIn => widthWork (crossingStage z.1)) :=
    Growth.fst (fun x => widthWork (crossingStage x))
  letI : Growth (fun z : ResidualIn => crossingWork z.1) := Growth.fst crossingWork
  unfold cutWork
  infer_instance

end BlockFlow.Impl.BuildWords.BuilderFrame
