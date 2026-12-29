import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRows
import Engine.RationalReductionDeterminacy
import MachineKit.MobileGrowth
import MachineKit.MobileOutput
import MachineKit.Retain

/-! Actual bounded local row call for the sparse outer builder.
Each scalar fraction normalizes independently, using the
verified rational reduction region and its operand-size fee. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
open Engine Engine.Library Engine.RationalWords MachineKit.Control Engine.Kernel
open BlockFlow.Impl.BuildWords.BuilderFrame (Vertex Edge Group)

-- Sketch: Each scalar record is read once and contributes
-- its normalization's own logarithmic work.
def vertexRawFee (z : Vertex) := reduceWork z.1+reduceWork z.2+1
def edgeRawFee (z : Edge) := reduceWork z.2.2.2.1+reduceWork z.2.2.2.2.1+
  reduceWork z.2.2.2.2.2.1+reduceWork z.2.2.2.2.2.2.2.1+
  reduceWork z.2.2.2.2.2.2.2.2.1+reduceWork z.2.2.2.2.2.2.2.2.2+5
def groupRawFee (z : Group) := reduceWork z.2.2.1+reduceWork z.2.2.2.1+
  reduceWork z.2.2.2.2.1+reduceWork z.2.2.2.2.2+4

instance : Growth vertexRawFee := by unfold vertexRawFee reduceWork; infer_instance
instance : Growth edgeRawFee := by unfold edgeRawFee reduceWork; infer_instance
instance : Growth groupRawFee := by unfold groupRawFee reduceWork; infer_instance

def vertexFee (z : Input × ℕ) := vertexRawFee (rawVertex z.1 z.2)
def edgeFee (z : Input × ℕ) := edgeRawFee (rawEdge z.1 z.2)
def groupFee (z : Input × ℕ) := groupRawFee (rawGroup z.1 z.2)

def vertexPrep : Algorithm (fun z : Input × ℕ => (rawVertex z.1 z.2,z)) := Algorithm.act _
def edgePrep : Algorithm (fun z : Input × ℕ => (rawEdge z.1 z.2,z)) := Algorithm.act _
def groupPrep : Algorithm (fun z : Input × ℕ => (rawGroup z.1 z.2,z)) := Algorithm.act _

noncomputable def vertexPrepCode := compile_invariant_region(InvariantProgram.infer vertexPrep.kernel)
noncomputable def edgePrepCode := compile_invariant_region(InvariantProgram.infer edgePrep.kernel)
noncomputable def groupPrepCode := compile_invariant_region(InvariantProgram.infer groupPrep.kernel)

instance : Growth vertexPrep.cost := by change Growth (fun _ : Input × ℕ => 1); infer_instance
instance : Growth edgePrep.cost := by change Growth (fun _ : Input × ℕ => 1); infer_instance
instance : Growth groupPrep.cost := by change Growth (fun _ : Input × ℕ => 1); infer_instance
instance : Growth vertexFee := by
  letI : Growth (fun z : Vertex × (Input × ℕ) => vertexRawFee z.1) := Growth.fst vertexRawFee
  exact vertexPrepCode.nextGrowth vertexPrep.correct (fun z => vertexRawFee z.1)
instance : Growth edgeFee := by
  letI : Growth (fun z : Edge × (Input × ℕ) => edgeRawFee z.1) := Growth.fst edgeRawFee
  exact edgePrepCode.nextGrowth edgePrep.correct (fun z => edgeRawFee z.1)
instance : Growth groupFee := by
  letI : Growth (fun z : Group × (Input × ℕ) => groupRawFee z.1) := Growth.fst groupRawFee
  exact groupPrepCode.nextGrowth groupPrep.correct (fun z => groupRawFee z.1)

/-- A local word computation always returns its original caller
array. There is no shared mutable alias on the normalization loop. -/
def vertexKeep : Algorithm (fun z : Input × ℕ => (z,vertex z.1 z.2)) :=
  (vertexPrep.thenDo (pairReduce.first (Input × ℕ))).map Prod.swap
def edgeKeep : Algorithm (fun z : Input × ℕ => (z,edge z.1 z.2)) :=
  (edgePrep.thenDo (edgeReduce.first (Input × ℕ))).map Prod.swap
def groupKeep : Algorithm (fun z : Input × ℕ => (z,group z.1 z.2)) :=
  (groupPrep.thenDo (groupReduce.first (Input × ℕ))).map Prod.swap

-- Sketch: Add the exact GCD and two-quotient allowance for each
-- raw operand and the constant record preparation actions.
theorem vertexCall_cost (z : Input × ℕ) : vertexCall.cost z≤vertexFee z := by
  generalize hz : rawVertex z.1 z.2 = x
  change 1+(reducePlan.cost (rawVertex z.1 z.2).1+reducePlan.cost (rawVertex z.1 z.2).2)≤_
  rw [hz]
  unfold vertexFee vertexRawFee
  rw [hz]
  have h₁ := reducePlan_cost x.1
  have h₂ := reducePlan_cost x.2
  omega

theorem edgeCall_cost (z : Input × ℕ) : edgeCall.cost z≤edgeFee z := by
  unfold edgeCall edgeFee
  dsimp only [Algorithm.prepare,Algorithm.thenDo,Algorithm.act,Algorithm.map,Algorithm.first,
    edgeReduce,pairReduce,Algorithm.second,edgeRawFee]
  have h₁ := reducePlan_cost (rawEdge z.1 z.2).2.2.2.1
  have h₂ := reducePlan_cost (rawEdge z.1 z.2).2.2.2.2.1
  have h₃ := reducePlan_cost (rawEdge z.1 z.2).2.2.2.2.2.1
  have h₄ := reducePlan_cost (rawEdge z.1 z.2).2.2.2.2.2.2.2.1
  have h₅ := reducePlan_cost (rawEdge z.1 z.2).2.2.2.2.2.2.2.2.1
  have h₆ := reducePlan_cost (rawEdge z.1 z.2).2.2.2.2.2.2.2.2.2
  omega

theorem groupCall_cost (z : Input × ℕ) : groupCall.cost z≤groupFee z := by
  unfold groupCall groupFee
  dsimp only [Algorithm.prepare,Algorithm.thenDo,Algorithm.act,Algorithm.map,Algorithm.first,
    groupReduce,pairReduce,Algorithm.second,groupRawFee]
  have h₁ := reducePlan_cost (rawGroup z.1 z.2).2.2.1
  have h₂ := reducePlan_cost (rawGroup z.1 z.2).2.2.2.1
  have h₃ := reducePlan_cost (rawGroup z.1 z.2).2.2.2.2.1
  have h₄ := reducePlan_cost (rawGroup z.1 z.2).2.2.2.2.2
  omega

-- Sketch: Returning the caller adds one final projection after
-- the same actual arithmetic whose cost is bounded above.
theorem vertexKeep_cost (z : Input × ℕ) : vertexKeep.cost z≤vertexFee z+1 := by
  change vertexCall.cost z+1≤_
  have h := vertexCall_cost z
  omega
theorem edgeKeep_cost (z : Input × ℕ) : edgeKeep.cost z≤edgeFee z+1 := by
  change edgeCall.cost z+1≤_
  have h := edgeCall_cost z
  omega
theorem groupKeep_cost (z : Input × ℕ) : groupKeep.cost z≤groupFee z+1 := by
  change groupCall.cost z+1≤_
  have h := groupCall_cost z
  omega

noncomputable def vertexCallTree : InvariantProgram vertexKeep.kernel :=
  .thenDo (.thenDo (.cached vertexPrepCode (.infer _)) (.infer _)) (.infer _)
noncomputable def edgeCallTree : InvariantProgram edgeKeep.kernel :=
  .thenDo (.thenDo (.cached edgePrepCode (.infer _)) (.infer _)) (.infer _)
noncomputable def groupCallTree : InvariantProgram groupKeep.kernel :=
  .thenDo (.thenDo (.cached groupPrepCode (.infer _)) (.infer _)) (.infer _)

set_option maxHeartbeats 20000000 in
-- Two scalar arithmetic calls are independently verified.
noncomputable def vertexCallCode := compile_invariant_region(vertexCallTree)
set_option maxHeartbeats 20000000 in
-- Six scalar arithmetic calls are independently verified.
noncomputable def edgeCallCode := compile_invariant_region(edgeCallTree)
set_option maxHeartbeats 20000000 in
-- Four scalar arithmetic calls are independently verified.
noncomputable def groupCallCode := compile_invariant_region(groupCallTree)

def vertexKeepFee (z : Input × ℕ) := vertexFee z+1
def edgeKeepFee (z : Input × ℕ) := edgeFee z+1
def groupKeepFee (z : Input × ℕ) := groupFee z+1
instance : Growth vertexKeepFee := by unfold vertexKeepFee; infer_instance
instance : Growth edgeKeepFee := by unfold edgeKeepFee; infer_instance
instance : Growth groupKeepFee := by unfold groupKeepFee; infer_instance

noncomputable def vertexCallBound : OutputBound (fun z : Input × ℕ => (z,vertex z.1 z.2)) :=
  Classical.choice (vertexCallCode.outputBound (time:=vertexKeepFee) (vertexKeep.correct.bound vertexKeep_cost))
noncomputable def edgeCallBound : OutputBound (fun z : Input × ℕ => (z,edge z.1 z.2)) :=
  Classical.choice (edgeCallCode.outputBound (time:=edgeKeepFee) (edgeKeep.correct.bound edgeKeep_cost))
noncomputable def groupCallBound : OutputBound (fun z : Input × ℕ => (z,group z.1 z.2)) :=
  Classical.choice (groupCallCode.outputBound (time:=groupKeepFee) (groupKeep.correct.bound groupKeep_cost))

end BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
