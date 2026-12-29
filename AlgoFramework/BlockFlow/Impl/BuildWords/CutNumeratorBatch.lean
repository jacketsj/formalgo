import BlockFlow.Impl.BuildWords.VertexNumeratorWord
import Engine.RationalSegmentCSR
import Engine.RationalAccTable

/-! A complete physical region for cut numerators. Compute the
split-vertex summands once, reduce their checked flags, then sum the
actual stored membership rows using a retained CSR reduction.
The original membership lists remain available for later passes. -/

namespace BlockFlow.Impl.BuildWords.CutNumeratorBatch
open Engine Engine.RationalWords MachineKit.Control

abbrev CSR := List Nat × List Nat
abbrev Input := VertexNumerator.Input × CSR
abbrev Saved := Nat × CSR
abbrev VertexOut := List IndexFold.Acc × Saved
abbrev ValueOut := AccTable.Output × Saved
abbrev SumOut := SegmentCSR.Output × Nat
abbrev Output := CSR × AccTable.Output

def firstPrepare (x : Input) : VertexNumerator.Input × Saved := (x.1,x.1.1,x.2)
def firstStage (x : Input) : VertexOut := (VertexNumerator.output x.1,x.1.1,x.2)
def firstPlan : Algorithm firstStage :=
  (VertexNumerator.plan.first Saved).prepare firstPrepare

def valueStage (z : VertexOut) : ValueOut := (AccTable.output z.1,z.2)
def valuePlan : Algorithm valueStage := AccTable.plan.first Saved

def sumPrepare (z : ValueOut) : SegmentCSR.Input × Nat := ((z.2.1,z.1.2,z.2.2),z.1.1)
def sumStage (z : ValueOut) : SumOut := (SegmentCSR.output (sumPrepare z).1,z.1.1)
def sumPlan : Algorithm sumStage := (SegmentCSR.plan.first Nat).prepare sumPrepare

def finishPrepare (z : SumOut) : List IndexFold.Acc × (CSR × Nat) :=
  (z.1.2,z.1.1.2.2,z.2)
def finishStage (z : SumOut) : Output :=
  let c := AccTable.output z.1.2
  (z.1.1.2.2,min c.1 z.2,c.2)
def finishPlan : Algorithm finishStage :=
  ((AccTable.plan.first (CSR × Nat)).prepare finishPrepare).map
    (fun z => (z.2.1,min z.1.1 z.2.2,z.1.2))

def output (x : Input) : Output := finishStage (sumStage (valueStage (firstStage x)))
def plan : Algorithm output :=
  ((firstPlan.thenDo valuePlan).thenDo sumPlan).thenDo finishPlan

theorem solves : plan.kernel.Solves (fun x y => y = output x) plan.cost := plan.correct

noncomputable def firstTree : InvariantProgram firstPlan.kernel :=
  .thenDo (.infer _) (VertexNumerator.cachedTree.first Saved)
noncomputable def valueTree : InvariantProgram valuePlan.kernel := AccTable.cachedTree.first Saved
noncomputable def sumTree : InvariantProgram sumPlan.kernel :=
  .thenDo (.infer _) (SegmentCSR.cachedTree.first Nat)
noncomputable def finishTree : InvariantProgram finishPlan.kernel :=
  .thenDo (.thenDo (.infer _) (AccTable.cachedTree.first (CSR × Nat))) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo firstTree valueTree) sumTree) finishTree

set_option maxHeartbeats 20000000 in
-- Compose four checked regions, retaining only the needed arrays between them.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

end BlockFlow.Impl.BuildWords.CutNumeratorBatch
