import Engine.FixedGridStateUpdate

/-!
# Selected finite arithmetic transition in shared storage

A price option reads one current column. A block option gathers just
its supported rows, invokes the composed scalar response and price
correction, then scatters the emitted changes directly into the retained
state and top heap. The scalar arithmetic receives exactly the gathered
primitive records. No pre-evaluated local response is a machine input.
-/

namespace Engine.FixedGrid.Storage

/-- Immutable static data, scalar parameters, shape, evolving shared
state and selected option code. The last code may be idle. -/
abbrev SelectedInput := Static × Params × Shape × Mutable × Nat

def selectedBlock (x : SelectedInput) : Nat := x.2.2.2.2-x.2.2.1.1

def blockRequest (x : SelectedInput) : BlockRequest :=
  (x.1,x.2.1,x.2.2.2.1.1,selectedBlock x)

def blockCoordinate (x : SelectedInput) : Nat :=
  (blockAt x.1 (selectedBlock x)).1

def selectedBlockOutput (x : SelectedInput) : BlockTransition.Output :=
  BlockTransition.transition (gather (blockRequest x))

def blockWriteInput (x : SelectedInput) : BlockWrite :=
  (x.2.2.1,blockCoordinate x,selectedBlock x,selectedBlockOutput x,x.2.2.2.1)

def blockStep (x : SelectedInput) : Mutable := applyBlock (blockWriteInput x)

def selectedPriceInput (x : SelectedInput) : Updates.PriceInput :=
  priceInput (x.1,x.2.1,x.2.2.2.1.1,x.2.2.2.2)

def selectedPriceOutput (x : SelectedInput) : Updates.ColumnUpdate :=
  Updates.priceUpdate (selectedPriceInput x)

def priceStep (x : SelectedInput) : Mutable :=
  applyPrice x.2.2.1 x.2.2.2.1 (selectedPriceOutput x)

/-- The price arithmetic uses the fixed-width column record. -/
def priceStepPlan : Algorithm priceStep :=
  let root := (Updates.pricePlan.first (Shape × Mutable)).prepare
    (fun x : SelectedInput => (selectedPriceInput x,(x.2.2.1,x.2.2.2.1)))
  root.thenDo (applyPricePlan.prepare (fun z : Updates.ColumnUpdate × Shape × Mutable =>
    (z.2.1,z.2.2,z.1)))

abbrev BlockContext := Shape × Nat × Nat × Mutable

set_option maxHeartbeats 1000000 in
-- Definitional alignment of the nested arithmetic and sparse write plans.
/-- The selected-row buffer is local to this call. The old dynamic
arrays are retained until the sparse output becomes available. -/
def blockStepPlan : Algorithm blockStep :=
  let localPlan := gatherPlan.thenDo BlockTransition.plan
  let root := (localPlan.first BlockContext).prepare (fun x : SelectedInput =>
    (blockRequest x,(x.2.2.1,blockCoordinate x,selectedBlock x,x.2.2.2.1)))
  root.thenDo (applyBlockPlan.prepare (fun z : BlockTransition.Output × BlockContext =>
    (z.2.1,z.2.2.1,z.2.2.2.1,z.1,z.2.2.2.2)))

def selectedStep (x : SelectedInput) : Mutable :=
  if x.2.2.2.2 < x.2.2.1.1 then priceStep x
  else if x.2.2.2.2 < x.2.2.1.1+x.2.2.1.2.1 then blockStep x
  else x.2.2.2.1

def selectedPlan : Algorithm selectedStep :=
  Algorithm.branch (fun x : SelectedInput => x.2.2.2.2 < x.2.2.1.1) priceStepPlan
    (Algorithm.branch (fun x : SelectedInput => x.2.2.2.2 < x.2.2.1.1+x.2.2.1.2.1)
      blockStepPlan (Algorithm.act (fun x : SelectedInput => x.2.2.2.1)))

/-- The local arithmetic has precisely one emitted column row per
gathered support entry. -/
theorem blockOutput_length (x : SelectedInput) :
    (selectedBlockOutput x).2.1.length = rowCount x.1 (selectedBlock x) := by
  simp [selectedBlockOutput,BlockTransition.transition,Updates.blockUpdate,blockRequest]

def priceStepWork (x : SelectedInput) : Nat :=
  Updates.priceWork (selectedPriceInput x)+priceWriteWork x.2.2.1+2

def blockStepWork (x : SelectedInput) : Nat :=
  gatherWork (blockRequest x)+BlockTransition.work (gather (blockRequest x))+
    2*(x.2.2.1.2.2.1+1)+12+
    rowCount x.1 (selectedBlock x)*(priceWriteWork x.2.2.1+4)+2

theorem priceStepPlan_cost_le (x : SelectedInput) : priceStepPlan.cost x ≤ priceStepWork x := by
  have h₁ := Updates.pricePlan_cost_le (selectedPriceInput x)
  have h₂ := applyPricePlan_cost_le (x.2.2.1,x.2.2.2.1,selectedPriceOutput x)
  change applyPricePlan.cost (x.2.2.1,x.2.2.2.1,selectedPriceOutput x) ≤
    priceWriteWork x.2.2.1 at h₂
  change 1+Updates.pricePlan.cost (selectedPriceInput x)+
    (1+applyPricePlan.cost (x.2.2.1,x.2.2.2.1,selectedPriceOutput x))≤_
  unfold priceStepWork
  omega

theorem blockStepPlan_cost_le (x : SelectedInput) : blockStepPlan.cost x ≤ blockStepWork x := by
  have h₁ := gatherPlan_cost_le (blockRequest x)
  have h₂ := BlockTransition.plan_cost_le (gather (blockRequest x))
  have h₃ := applyBlockPlan_cost_le (blockWriteInput x)
  change applyBlockPlan.cost (blockWriteInput x) ≤
    2*(x.2.2.1.2.2.1+1)+12+(selectedBlockOutput x).2.1.length*(priceWriteWork x.2.2.1+4) at h₃
  rw [blockOutput_length] at h₃
  change 1+(gatherPlan.cost (blockRequest x)+BlockTransition.plan.cost (gather (blockRequest x)))+
    (1+applyBlockPlan.cost (blockWriteInput x))≤_
  unfold blockStepWork
  omega

/-- A uniform work estimate is available without evaluating the
arithmetic output, and retains the selected support length. -/
def selectedWork (x : SelectedInput) : Nat := max (priceStepWork x) (blockStepWork x)+2

theorem selectedPlan_cost_le (x : SelectedInput) : selectedPlan.cost x ≤ selectedWork x := by
  have hp := priceStepPlan_cost_le x
  have hb := blockStepPlan_cost_le x
  change 1+max (priceStepPlan.cost x) (1+max (blockStepPlan.cost x) 1)≤_
  unfold selectedWork
  have h : 1 ≤ priceStepWork x := by unfold priceStepWork; omega
  omega

end Engine.FixedGrid.Storage
