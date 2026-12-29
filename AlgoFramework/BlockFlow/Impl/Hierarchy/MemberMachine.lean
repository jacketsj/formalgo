import BlockFlow.Impl.Hierarchy.MemberExact

/-! # Supply the next level with an indexed prefix

Compute the family once, invert the actual stored rows, and
read the last committed frame in order. The forward table can
be released because the caller retains the flat label history.
-/

namespace BlockFlow.Impl.Hierarchy.MemberWords
open Engine Engine.Library MachineKit.Control
open SuffixWords (Head Table Keep)

abbrev Mid := FamilyTranspose.Transposed × Head
abbrev Output := Head × Nat × List Nat × Table

def topCell (x : Head) (i : Nat) :=
  Coordinates.read x.2.2.2 ((x.1-1)*x.2.1+i)

def top (x : Head) := (List.range x.2.1).map (topCell x)

def arrange (z : Keep) := (transposeInput z,z.1)

def finish (z : Mid) : Output := (z.2,z.1.1.2.1,top z.2,z.1.2)

def transpose : Algorithm FamilyTranspose.output :=
  ⟨FamilyTranspose.plan.kernel,FamilyTranspose.work,FamilyTranspose.solves⟩

def inverted (z : Keep) : Mid := (FamilyTranspose.output (transposeInput z),z.1)
def invertPlan : Algorithm inverted := (transpose.first Head).prepare arrange

def finishPlan : Algorithm finish :=
  (Algorithm.fillRows (fun z : Mid => z.2.2.1) (fun z => topCell z.2)).map
    (fun z => (z.1.2,z.1.1.1.2.1,z.2,z.1.1.2))

def output (x : Head) := finish (inverted (SuffixWords.materialize x))

def plan : Algorithm output := (SuffixWords.program.thenDo invertPlan).thenDo finishPlan

def indexPrice (z : Keep) :=
  1 + FamilyTranspose.work (transposeInput z) + (z.1.2.1+1+(2*z.1.2.1+3)+1)

def work (x : Head) := SuffixWords.work x + indexPrice (SuffixWords.materialize x)

-- Sketch: Keep the original prefix throughout the transpose.
-- The last tabulation only depends on the (fixed) frame width.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  unfold work indexPrice
  rw [← Nat.add_assoc]
  exact le_rfl

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

noncomputable def indexTree : InvariantProgram (Algorithm.act transposeInput).kernel := .infer _
noncomputable def indexCode := compile_invariant_region(indexTree)

instance : Growth indexPrice := by
  have h : (Algorithm.act transposeInput).kernel.Solves
      (fun x y => y = transposeInput x) (fun _ => 1) := (Algorithm.act transposeInput).correct
  letI := indexCode.nextGrowth h FamilyTranspose.work
  unfold indexPrice
  infer_instance

instance : Growth work := by
  letI := SuffixWords.fullCode.nextGrowth SuffixWords.solves indexPrice
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.cached SuffixWords.fullCode SuffixWords.fullTree)
    (.thenDo (.infer _) (.retain FamilyTranspose.code FamilyTranspose.tree Head))) (.infer _)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Hierarchy.MemberWords
