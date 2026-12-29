import Engine.Library.FlatRuns.Correct
import BlockFlow.Impl.BuildWords.BuilderFrame
import BlockFlow.Impl.BuildWords.BalanceBatchWord
import BlockFlow.Impl.BuildWords.CapacityBatchWord
import BlockFlow.Impl.BuildWords.LoadBatchWord
import Engine.RationalAccTable

/-! The original three residual batches consume only actual raw
source fields from one retained solver frame. Each batch's projected
arrays are physically allocated and filled before its cached call.
The returned flags and canonical value tables survive until the
cut numerator and column normalization stages. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

abbrev Residual := AccTable.Output
abbrev Residuals := Residual × Residual × Residual

def balanceEdge (x : Input) (i : Nat) : Balance.Edge :=
  let e := edge x i
  (tail e,head e,flow e)
def balanceHeader (x : Input) (i : Nat) : BalanceBatch.Header :=
  (i,Segments.start (incidence x) i,Segments.size (incidence x) i,(vertex x i).1)

def balanceInput (x : Input) : BalanceBatch.Env :=
  (C x,((List.range (m x)).map (balanceEdge x),(incidence x).2),n x,
    (List.range (n x)).map (balanceHeader x))

def balancePrepare : Algorithm (fun x => (balanceInput x,x)) :=
  (((Algorithm.fillRows m balanceEdge).thenDo
    (Algorithm.fillRows (fun z : Input × List Balance.Edge => n z.1)
      (fun z i => balanceHeader z.1 i))).thenDo
    (Algorithm.fillRows (fun z : (Input × List Balance.Edge) × List BalanceBatch.Header =>
      (incidence z.1.1).2.length) (fun z i => Coordinates.read (incidence z.1.1).2 i))).map
      (fun z => ((C z.1.1.1,(z.1.1.2,z.2),n z.1.1.1,z.1.2),z.1.1.1)) |>.congr
        (fun x => by rw [Engine.Library.FlatRuns.read_range]; rfl)

def balanceRows (x : Input) : List IndexFold.Acc := (BalanceBatch.build (balanceInput x)).2
def balanceStage (x : Input) : Input × Residual := (x,AccTable.output (balanceRows x))
def balancePlan : Algorithm balanceStage :=
  (((balancePrepare.thenDo (BalanceBatch.buildPlan.first Input)).map
    (fun z => (z.1.2,z.2))).thenDo (AccTable.plan.first Input)).map Prod.swap

def capacityHeader (x : Input) (i : Nat) : CapacityBatch.Header :=
  let e := edge x i
  (flow e,slack e,capacity e)
def capacityInput (x : Input) : CapacityBatch.Env :=
  (C x,0,m x,(List.range (m x)).map (capacityHeader x))
def capacityPrepare : Algorithm (fun x => (capacityInput x,x)) :=
  (Algorithm.fillRows m capacityHeader).map (fun z => ((C z.1,0,m z.1,z.2),z.1))
def capacityRows (x : Input) : List IndexFold.Acc := (CapacityBatch.build (capacityInput x)).2
def capacityStage (x : Input) : Input × Residual := (x,AccTable.output (capacityRows x))
def capacityPlan : Algorithm capacityStage :=
  (((capacityPrepare.thenDo (CapacityBatch.plan.first Input)).map
    (fun z => (z.1.2,z.2))).thenDo (AccTable.plan.first Input)).map Prod.swap

def loadHeader (x : Input) (i : Nat) : LoadBatch.Header :=
  (Segments.start (members x) i,Segments.size (members x) i,load (group x i))
def flowWord (x : Input) (i : Nat) : Words := flow (edge x i)
def loadInput (x : Input) : LoadBatch.Env :=
  (C x,((List.range (m x)).map (flowWord x),(members x).2),groups x,
    (List.range (groups x)).map (loadHeader x))
def loadPrepare : Algorithm (fun x => (loadInput x,x)) :=
  (((Algorithm.fillRows m flowWord).thenDo
    (Algorithm.fillRows (fun z : Input × List Words => groups z.1)
      (fun z i => loadHeader z.1 i))).thenDo
    (Algorithm.fillRows (fun z : (Input × List Words) × List LoadBatch.Header =>
      (members z.1.1).2.length) (fun z i => Coordinates.read (members z.1.1).2 i))).map
      (fun z => ((C z.1.1.1,(z.1.1.2,z.2),groups z.1.1.1,z.1.2),z.1.1.1)) |>.congr
        (fun x => by rw [Engine.Library.FlatRuns.read_range]; rfl)
def loadRows (x : Input) : List IndexFold.Acc := (LoadBatch.build (loadInput x)).2
def loadStage (x : Input) : Input × Residual := (x,AccTable.output (loadRows x))
def loadPlan : Algorithm loadStage :=
  (((loadPrepare.thenDo (LoadBatch.plan.first Input)).map
    (fun z => (z.1.2,z.2))).thenDo (AccTable.plan.first Input)).map Prod.swap

def residualStage (x : Input) : Input × Residuals :=
  (x,(balanceStage x).2,(capacityStage x).2,(loadStage x).2)
def residualPlan : Algorithm residualStage :=
  ((balancePlan.thenDo (capacityPlan.first Residual)).thenDo
    ((loadPlan.first (Residual × Residual)).prepare
      (fun z : (Input × Residual) × Residual => (z.1.1,z.2,z.1.2)))).map
      (fun z => (z.1.1,z.2.1,z.2.2,z.1.2))

def balanceWork (x : Input) := 3*(m x+n x+(incidence x).2.length)+12+
  BalanceBatch.buildWork (balanceInput x)+AccTable.work (balanceRows x)+3
def capacityWork (x : Input) := 3*m x+5+CapacityBatch.work (capacityInput x)+
  AccTable.work (capacityRows x)+3
def loadWork (x : Input) := 3*(m x+groups x+(members x).2.length)+12+
  LoadBatch.work (loadInput x)+AccTable.work (loadRows x)+3
def residualWork (x : Input) := balanceWork x+capacityWork x+loadWork x+2

theorem balancePlan_cost (x : Input) : balancePlan.cost x≤balanceWork x := by
  have ha := AccTable.plan_cost (balanceRows x)
  change (m x+1+(2*m x+3))+(n x+1+(2*n x+3))+
    ((incidence x).2.length+1+(2*(incidence x).2.length+3))+1+
    BalanceBatch.buildPlan.cost (balanceInput x)+1+AccTable.plan.cost (balanceRows x)+1≤_
  have hc : BalanceBatch.buildPlan.cost (balanceInput x)=BalanceBatch.buildWork (balanceInput x) := rfl
  rw [hc]
  unfold balanceWork
  omega

theorem capacityPlan_cost (x : Input) : capacityPlan.cost x≤capacityWork x := by
  have ha := AccTable.plan_cost (capacityRows x)
  change (m x+1+(2*m x+3))+1+CapacityBatch.plan.cost (capacityInput x)+1+
    AccTable.plan.cost (capacityRows x)+1≤_
  have hc : CapacityBatch.plan.cost (capacityInput x)=CapacityBatch.work (capacityInput x) := rfl
  rw [hc]
  unfold capacityWork
  omega

theorem loadPlan_cost (x : Input) : loadPlan.cost x≤loadWork x := by
  have ha := AccTable.plan_cost (loadRows x)
  change (m x+1+(2*m x+3))+(groups x+1+(2*groups x+3))+
    ((members x).2.length+1+(2*(members x).2.length+3))+1+
    LoadBatch.plan.cost (loadInput x)+1+AccTable.plan.cost (loadRows x)+1≤_
  have hc : LoadBatch.plan.cost (loadInput x)=LoadBatch.work (loadInput x) := rfl
  rw [hc]
  unfold loadWork
  omega

theorem residualPlan_cost (x : Input) : residualPlan.cost x≤residualWork x := by
  have h₁ := balancePlan_cost x
  have h₂ := capacityPlan_cost x
  have h₃ := loadPlan_cost x
  change balancePlan.cost x+capacityPlan.cost x+(1+loadPlan.cost x)+1≤_
  unfold residualWork
  omega

-- Machine layouts retain the full flat frame alongside each local array.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def balanceTree : InvariantProgram balancePlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (BalanceBatch.cachedTree.first Input)) (.infer _))
    (AccTable.cachedTree.first Input)) (.infer _)
noncomputable def capacityTree : InvariantProgram capacityPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (CapacityBatch.cachedTree.first Input)) (.infer _))
    (AccTable.cachedTree.first Input)) (.infer _)
noncomputable def loadTree : InvariantProgram loadPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (LoadBatch.cachedTree.first Input)) (.infer _))
    (AccTable.cachedTree.first Input)) (.infer _)

end BlockFlow.Impl.BuildWords.BuilderFrame
