import BlockFlow.Impl.BuildWords.BuilderResidualPrepCode

/-! Polynomial machine word-cap bounds for residual and coefficient
preparations. These estimates propagate through actual checked
indexed fills. The displayed execution prices remain the original
per-region work formulas. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Resolve the concrete tuple and packed row representations.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

private instance : Growth m := by unfold m; infer_instance
private instance : Growth n := by unfold n; infer_instance
private instance : Growth groups := by unfold groups; infer_instance
private instance : Growth (fun x : Input => (incidence x).2.length) := by unfold incidence; infer_instance
private instance : Growth (fun x : Input => (members x).2.length) := by unfold members; infer_instance

private theorem balanceRows_length (x : Input) : (balanceRows x).length=n x := by
  unfold balanceRows BalanceBatch.build BalanceBatch.output
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [BalanceBatch.allocated])]
  simp [BalanceBatch.allocated,balanceInput]

private theorem capacityRows_length (x : Input) : (capacityRows x).length=m x := by
  unfold capacityRows CapacityBatch.build RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  simp [RowBatch.allocated,capacityInput]

private theorem loadRows_length (x : Input) : (loadRows x).length=groups x := by
  unfold loadRows LoadBatch.build RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  simp [RowBatch.allocated,loadInput]

instance balanceWorkGrowth : Growth balanceWork := by
  letI : Growth balancePrepare.cost := by
    change Growth (fun x : Input => m x+1+(2*m x+3)+(n x+1+(2*n x+3))+
      ((incidence x).2.length+1+(2*(incidence x).2.length+3))+1)
    unfold m n incidence
    infer_instance
  letI : Growth (fun z : BalanceBatch.Env × Input => BalanceBatch.buildWork z.1) :=
    Growth.fst BalanceBatch.buildWork
  letI : Growth (fun x : Input => BalanceBatch.buildWork (balanceInput x)) :=
    balancePrepCode.nextGrowth balancePrepare.correct (fun z : BalanceBatch.Env × Input => BalanceBatch.buildWork z.1)
  unfold balanceWork
  simp only [AccTable.work,balanceRows_length]
  unfold m n incidence
  infer_instance

instance capacityWorkGrowth : Growth capacityWork := by
  letI : Growth capacityPrepare.cost := by
    change Growth (fun x : Input => m x+1+(2*m x+3)+1)
    unfold m
    infer_instance
  letI : Growth (fun z : CapacityBatch.Env × Input => CapacityBatch.work z.1) :=
    Growth.fst CapacityBatch.work
  letI : Growth (fun x : Input => CapacityBatch.work (capacityInput x)) :=
    capacityPrepCode.nextGrowth capacityPrepare.correct (fun z : CapacityBatch.Env × Input => CapacityBatch.work z.1)
  unfold capacityWork
  simp only [AccTable.work,capacityRows_length]
  unfold m
  infer_instance

instance loadWorkGrowth : Growth loadWork := by
  letI : Growth loadPrepare.cost := by
    change Growth (fun x : Input => m x+1+(2*m x+3)+(groups x+1+(2*groups x+3))+
      ((members x).2.length+1+(2*(members x).2.length+3))+1)
    unfold m groups members
    infer_instance
  letI : Growth (fun z : LoadBatch.Env × Input => LoadBatch.work z.1) :=
    Growth.fst LoadBatch.work
  letI : Growth (fun x : Input => LoadBatch.work (loadInput x)) :=
    loadPrepCode.nextGrowth loadPrepare.correct (fun z : LoadBatch.Env × Input => LoadBatch.work z.1)
  unfold loadWork
  simp only [AccTable.work,loadRows_length]
  unfold m groups members
  infer_instance

instance residualWorkGrowth : Growth residualWork := by unfold residualWork; infer_instance


end BlockFlow.Impl.BuildWords.BuilderFrame
