import BlockFlow.Impl.BuildWords.BuilderResiduals
import BlockFlow.Impl.BuildWords.CutNumeratorBatchCost
import BlockFlow.Impl.BuildWords.CutWidthBatch
import BlockFlow.Impl.BuildWords.CutCrossingWord
import Engine.ProjectRows

/-! Build actual cut numerators and oriented crossing widths. Both
operations receive the retained incidence/membership CSR through
explicit indexed copies. The split-vertex preparation uses the
already computed balance and capacity residual arrays. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords Engine.Library MachineKit.Control

/-- Retained frame, load residual, and cut numerator result. -/
abbrev NumeratorOut := Input × Residual × Nat × List Words
abbrev ResidualIn := Input × Residuals
abbrev NumSaved := Input × Residual × Nat

def capacityHead (z : ResidualIn) (i : Nat) : VertexNumerator.Edge :=
  (head (edge z.1 i),Coordinates.read z.2.2.1.2 i)
def numeratorInput (z : ResidualIn) : CutNumeratorBatch.Input :=
  ((C z.1,z.2.1.2,(List.range (m z.1)).map (capacityHead z),incidence z.1),cutMembers z.1)
def numeratorFlag (z : ResidualIn) := min z.2.1.1 z.2.2.1.1

def numeratorPrepare : Algorithm (fun z => (numeratorInput z,z.1,z.2.2.2,numeratorFlag z)) :=
  (((((Algorithm.fillRows (fun z : ResidualIn => m z.1) capacityHead).thenDo
    (Algorithm.projectRows (fun z : ResidualIn × List VertexNumerator.Edge => (incidence z.1.1).1))).thenDo
    (Algorithm.projectRows (fun z : (ResidualIn × List VertexNumerator.Edge) × List Nat =>
      (incidence z.1.1.1).2))).thenDo
    (Algorithm.projectRows (fun z : ((ResidualIn × List VertexNumerator.Edge) × List Nat) × List Nat =>
      (cutMembers z.1.1.1.1).1))).thenDo
    (Algorithm.projectRows (fun z : (((ResidualIn × List VertexNumerator.Edge) × List Nat) × List Nat) × List Nat =>
      (cutMembers z.1.1.1.1.1).2))).map (fun z =>
        (((C z.1.1.1.1.1.1,z.1.1.1.1.1.2.1.2,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2),z.1.2,z.2),
          z.1.1.1.1.1.1,z.1.1.1.1.1.2.2.2,numeratorFlag z.1.1.1.1.1))

def numeratorStage (z : ResidualIn) : NumeratorOut :=
  let r := CutNumeratorBatch.output (numeratorInput z)
  (z.1,z.2.2.2,min (numeratorFlag z) r.2.1,r.2.2)
def numeratorPlan : Algorithm numeratorStage :=
  (numeratorPrepare.thenDo (CutNumeratorBatch.plan.first NumSaved)).map
    (fun z => (z.2.1,z.2.2.1,min z.2.2.2 z.1.2.1,z.1.2.2))

def endpoint (x : Input) (i : Nat) : HalfIncidence.Edge := (tail (edge x i),head (edge x i))
def crossingInput (x : Input) : CutCrossingWord.Input :=
  ((n x,m x,(List.range (m x)).map (endpoint x),incidence x),cutMembers x)
def crossingPrepare : Algorithm (fun x => (crossingInput x,x)) :=
  (((((Algorithm.fillRows m endpoint).thenDo
    (Algorithm.projectRows (fun z : Input × List HalfIncidence.Edge => (incidence z.1).1))).thenDo
    (Algorithm.projectRows (fun z : (Input × List HalfIncidence.Edge) × List Nat => (incidence z.1.1).2))).thenDo
    (Algorithm.projectRows (fun z : ((Input × List HalfIncidence.Edge) × List Nat) × List Nat =>
      (cutMembers z.1.1.1).1))).thenDo
    (Algorithm.projectRows (fun z : (((Input × List HalfIncidence.Edge) × List Nat) × List Nat) × List Nat =>
      (cutMembers z.1.1.1.1).2))).map (fun z =>
        (((n z.1.1.1.1.1,m z.1.1.1.1.1,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2),z.1.2,z.2),
          z.1.1.1.1.1))
def crossingStage (x : Input) : Input × CSR := (x,(CutCrossingWord.output (crossingInput x)).2)
def crossingPlan : Algorithm crossingStage :=
  (crossingPrepare.thenDo (CutCrossingWord.plan.first Input)).map (fun z => (z.2,z.1.2))

def halfValue (x : Input) (i : Nat) : Words :=
  if i < m x then flow (edge x i) else slack (edge x (i-m x))
def halfValues (x : Input) := (List.range (2*m x)).map (halfValue x)
def widthInput (z : Input × CSR) : CutWidthBatch.Input :=
  (C z.1,halfValues z.1,z.2)
def widthPrepare : Algorithm (fun z => (widthInput z,z.1)) :=
  (Algorithm.fillRows (fun z : Input × CSR => 2*m z.1) (fun z i => halfValue z.1 i)).map
    (fun z => ((C z.1.1,z.2,z.1.2),z.1.1))
def widthStage (z : Input × CSR) : Input × CutWidthBatch.Output :=
  (z.1,CutWidthBatch.output (widthInput z))
def widthPlan : Algorithm widthStage :=
  (widthPrepare.thenDo (CutWidthBatch.plan.first Input)).map Prod.swap

abbrev CutOut := Input × CSR × Residual × Residual × Nat × List Words
def cutStage (z : ResidualIn) : CutOut :=
  let u := numeratorStage z
  let v := widthStage (crossingStage u.1)
  (v.1,v.2.1,v.2.2,u.2.1,u.2.2)
def cutPlan : Algorithm cutStage :=
  ((numeratorPlan.thenDo (crossingPlan.first (Residual × Nat × List Words))).thenDo
    (widthPlan.first (Residual × Nat × List Words))).map
      (fun z => (z.1.1,z.1.2.1,z.1.2.2,z.2))

def topologyWork (x : Input) := 3*((incidence x).1.length+(incidence x).2.length+
  (cutMembers x).1.length+(cutMembers x).2.length)+3*m x+21
def numeratorWork (z : ResidualIn) := topologyWork z.1+CutNumeratorBatch.work (numeratorInput z)+1
def crossingWork (x : Input) := topologyWork x+CutCrossingWord.work (crossingInput x)+1
def widthWork (z : Input × CSR) := 6*m z.1+6+CutWidthBatch.work (widthInput z)
def cutWork (z : ResidualIn) := numeratorWork z+crossingWork z.1+widthWork (crossingStage z.1)+1

theorem numeratorPlan_cost (z : ResidualIn) : numeratorPlan.cost z≤numeratorWork z := by
  have hn := CutNumeratorBatch.plan_cost (numeratorInput z)
  unfold numeratorPlan numeratorPrepare
  simp only [Algorithm.thenDo,Algorithm.map,Algorithm.first,Algorithm.act,
    Algorithm.fillRows,Algorithm.projectRows_cost]
  unfold numeratorWork topologyWork
  omega

theorem crossingPlan_cost (x : Input) : crossingPlan.cost x≤crossingWork x := by
  have hc := CutCrossingWord.plan_cost (crossingInput x)
  unfold crossingPlan crossingPrepare
  simp only [Algorithm.thenDo,Algorithm.map,Algorithm.first,Algorithm.act,
    Algorithm.fillRows,Algorithm.projectRows_cost]
  unfold crossingWork topologyWork
  omega

theorem widthPlan_cost (z : Input × CSR) : widthPlan.cost z≤widthWork z := by
  have hw := CutWidthBatch.plan_cost (widthInput z)
  change (2*m z.1+1+(2*(2*m z.1)+3)+1)+CutWidthBatch.plan.cost (widthInput z)+1≤_
  unfold widthWork
  omega

set_option maxHeartbeats 2000000 in
-- Reduce the three independent product lifts at their exact costs.
theorem cutPlan_cost (z : ResidualIn) : cutPlan.cost z≤cutWork z := by
  have hn := numeratorPlan_cost z
  have hc := crossingPlan_cost z.1
  have hw := widthPlan_cost (crossingStage z.1)
  unfold cutPlan
  simp only [Algorithm.thenDo,Algorithm.first,Algorithm.map,Algorithm.act]
  rw [show (numeratorStage z).1=z.1 from rfl]
  unfold cutWork
  omega

-- Each region carries the complete frame across an ownership-taking call.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def numeratorTree : InvariantProgram numeratorPlan.kernel :=
  .thenDo (.thenDo (.infer _) (CutNumeratorBatch.cachedTree.first NumSaved)) (.infer _)
noncomputable def crossingTree : InvariantProgram crossingPlan.kernel :=
  .thenDo (.thenDo (.infer _) (CutCrossingWord.cachedTree.first Input)) (.infer _)
noncomputable def widthTree : InvariantProgram widthPlan.kernel :=
  .thenDo (.thenDo (.infer _) (CutWidthBatch.cachedTree.first Input)) (.infer _)
noncomputable def cutTree : InvariantProgram cutPlan.kernel :=
  .thenDo (.thenDo (.thenDo numeratorTree (crossingTree.first (Residual × Nat × List Words)))
    (widthTree.first (Residual × Nat × List Words))) (.infer _)

end BlockFlow.Impl.BuildWords.BuilderFrame
