import BlockFlow.Impl.BuildWords.RecordStorage
import BlockFlow.Impl.BuildWords.BuilderCuts
import BlockFlow.Impl.BuildWords.ColumnBatch
import BlockFlow.Impl.BuildWords.RecordBatchWord

/-! The computed cut and load residuals and widths feed the actual
normalization batch. Only raw source loads and half values are read
again. The shared entry stream carries the resulting signed and
absolute coefficients into the two physical sparse views. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

abbrev Normalized := Input × CSR × Nat × List NormalizeBatch.Result
abbrev ColumnSaved := Input × CSR × Nat

def columnLoad (x : Input) (i : Nat) := load (group x i)
def columnInput (z : CutOut) : ColumnBatch.Input :=
  (C z.1,step z.1,z.2.2.1.2,z.2.2.2.2.2,
    (List.range (groups z.1)).map (columnLoad z.1),z.2.2.2.1.2)
def cutFlags (z : CutOut) := min (min z.2.2.1.1 z.2.2.2.1.1) z.2.2.2.2.1
def columnPrepare : Algorithm (fun z => (columnInput z,z.1,z.2.1,cutFlags z)) :=
  (Algorithm.fillRows (fun z : CutOut => groups z.1) (fun z i => columnLoad z.1 i)).map
    (fun z => ((C z.1.1,step z.1.1,z.1.2.2.1.2,z.1.2.2.2.2.2,z.2,z.1.2.2.2.1.2),
      z.1.1,z.1.2.1,cutFlags z.1))
def columnStage (z : CutOut) : Normalized :=
  (z.1,z.2.1,cutFlags z,ColumnBatch.output (columnInput z))
def columnPlan : Algorithm columnStage :=
  (columnPrepare.thenDo (ColumnBatch.plan.first ColumnSaved)).map
    (fun z => (z.2.1,z.2.2.1,z.2.2.2,z.1))

def groupKey (x : Input) (i : Nat) := groupOf (edge x i)
def blockKey (x : Input) (i : Nat) := blockOf (group x i)
def recordInput (z : Normalized) : RecordBatch.Input :=
  (C z.1,m z.1,cuts z.1,z.2.1,halfValues z.1,z.2.2.2,
    (List.range (m z.1)).map (groupKey z.1),(List.range (groups z.1)).map (blockKey z.1))

abbrev RecordSaved := Nat × Nat × Nat × Nat × List Nat
abbrev StoreSaved := Nat × Nat × List NormalizeBatch.Result × List Nat
abbrev RecordsOut := RecordStorage.Input × StoreSaved

def recordPrepare : Algorithm (fun z => (recordInput z,C z.1,q z.1,p z.1,z.2.2.1,coordinates z.1)) :=
  (((Algorithm.fillRows (fun z : Normalized => 2*m z.1) (fun z i => halfValue z.1 i)).thenDo
    (Algorithm.fillRows (fun z : Normalized × List Words => m z.1.1)
      (fun z i => groupKey z.1.1 i))).thenDo
    (Algorithm.fillRows (fun z : (Normalized × List Words) × List Nat => groups z.1.1.1)
      (fun z i => blockKey z.1.1.1 i))).map
      (fun z => ((C z.1.1.1.1,m z.1.1.1.1,cuts z.1.1.1.1,z.1.1.1.2.1,z.1.1.2,
          z.1.1.1.2.2.2,z.1.2,z.2),
        C z.1.1.1.1,q z.1.1.1.1,p z.1.1.1.1,z.1.1.1.2.2.1,coordinates z.1.1.1.1))
def recordStage (z : Normalized) : RecordsOut :=
  let r := RecordBatch.output (recordInput z)
  ((q z.1,p z.1,r.2.length,r.2),C z.1,z.2.2.1,r.1,coordinates z.1)
def recordPlan : Algorithm recordStage :=
  (recordPrepare.thenDo (RecordBatch.plan.first RecordSaved)).map
    (fun z => ((z.2.2.1,z.2.2.2.1,z.1.2.length,z.1.2),z.2.1,z.2.2.2.2.1,z.1.1,z.2.2.2.2.2))

def columnWork (z : CutOut) := 3*groups z.1+6+ColumnBatch.work (columnInput z)
def recordWork (z : Normalized) := 9*m z.1+3*groups z.1+14+RecordBatch.work (recordInput z)

theorem columnPlan_cost (z : CutOut) : columnPlan.cost z≤columnWork z := by
  have hc := ColumnBatch.plan_cost (columnInput z)
  change groups z.1+1+(2*groups z.1+3)+1+ColumnBatch.plan.cost (columnInput z)+1≤_
  unfold columnWork
  omega

theorem recordPlan_cost (z : Normalized) : recordPlan.cost z≤recordWork z := by
  have hr := RecordBatch.plan_cost (recordInput z)
  change (2*m z.1+1+(2*(2*m z.1)+3))+(m z.1+1+(2*m z.1+3))+
    (groups z.1+1+(2*groups z.1+3))+1+RecordBatch.plan.cost (recordInput z)+1≤_
  unfold recordWork
  omega

-- The frame and region outputs have nested concrete product layouts.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def columnTree : InvariantProgram columnPlan.kernel :=
  .thenDo (.thenDo (.infer _) (ColumnBatch.cachedTree.first ColumnSaved)) (.infer _)
noncomputable def recordTree : InvariantProgram recordPlan.kernel :=
  .thenDo (.thenDo (.infer _) (RecordBatch.cachedTree.first RecordSaved)) (.infer _)

end BlockFlow.Impl.BuildWords.BuilderFrame
