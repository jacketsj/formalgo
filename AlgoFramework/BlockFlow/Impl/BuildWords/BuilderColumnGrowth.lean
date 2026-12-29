import BlockFlow.Impl.BuildWords.BuilderColumnPrepCode

/-! Word-cap growth for normalization and record construction,
propagated through the checked raw-array preparation regions. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Resolve the concrete tuple and packed row representations.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

private instance : Growth columnPrepare.cost := by
  change Growth (fun z : CutOut => groups z.1+1+(2*groups z.1+3)+1)
  unfold groups
  infer_instance

private instance : Growth recordPrepare.cost := by
  change Growth (fun z : Normalized => 2*m z.1+1+(2*(2*m z.1)+3)+
    (m z.1+1+(2*m z.1+3))+(groups z.1+1+(2*groups z.1+3))+1)
  unfold m groups
  infer_instance

instance columnWorkGrowth : Growth columnWork := by
  letI : Growth (fun z : ColumnBatch.Input × ColumnSaved => ColumnBatch.work z.1) :=
    Growth.fst ColumnBatch.work
  letI : Growth (fun z : CutOut => ColumnBatch.work (columnInput z)) :=
    columnPrepCode.nextGrowth columnPrepare.correct
      (fun z : ColumnBatch.Input × ColumnSaved => ColumnBatch.work z.1)
  unfold columnWork groups
  infer_instance

instance recordWorkGrowth : Growth recordWork := by
  letI : Growth (fun z : RecordBatch.Input × RecordSaved => RecordBatch.work z.1) :=
    Growth.fst RecordBatch.work
  letI : Growth (fun z : Normalized => RecordBatch.work (recordInput z)) :=
    recordPrepCode.nextGrowth recordPrepare.correct
      (fun z : RecordBatch.Input × RecordSaved => RecordBatch.work z.1)
  unfold recordWork m groups
  infer_instance

end BlockFlow.Impl.BuildWords.BuilderFrame
