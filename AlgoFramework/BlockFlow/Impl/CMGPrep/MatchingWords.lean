import BlockFlow.Impl.CMGPrep.RawScaleWord
import Engine.NaturalRawFlow
import Engine.Library.ShortcutReversePipeline
import Engine.Library.ShortcutRecordsCode
import MachineKit.Retain

/-! # Complete physical matching from a fair answer

Prepare the common signed scale once, restrict the actual
fair answer to surviving endpoints, compute its common-grid
imbalance, execute the corrected sparse shortcut pipeline,
and convert the occupied terminal prefix to canonical
rational rows for future projection replay. All regions
retain only the arrays needed by later stages. -/

namespace BlockFlow.Impl.CMGPrep.MatchingWords

open Engine Engine.RationalWords Engine.FixedGrid Engine.Library MachineKit.Control

abbrev RawData := Nat × Nat × Nat × Nat × List (Nat × Nat) × List Nat × List Words
abbrev Targets := Nat × List Nat
abbrev Input := RawScaleWord.Input × RawData × Targets
abbrev ScaleSaved := RawData × Targets
abbrev RawSaved := Nat × Targets
abbrev Output := ShortcutRecordsWord.Output

/-- The scale's single guarded status is retained through
all subsequent physical regions. -/
def scaleStage (x : Input) : Registers.Input × ScaleSaved := (RawScaleWord.output x.1,x.2)
def scalePlan : Algorithm scaleStage := (⟨RawScaleWord.plan.kernel,RawScaleWord.work,RawScaleWord.solves⟩ : Algorithm RawScaleWord.output).first ScaleSaved

def rawInput (z : Registers.Input × ScaleSaved) : NaturalRawFlow.Input × RawSaved :=
  let d := z.2.1
  let r := RawScaleWord.scale z.1
  ((d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2,r.2),r.1,z.2.2)

def rawStage (z : Registers.Input × ScaleSaved) : NaturalRawFlow.Output × RawSaved :=
  let x := rawInput z
  (NaturalRawFlow.output x.1,x.2)

def rawPlan : Algorithm rawStage :=
  ((⟨NaturalRawFlow.plan.kernel,NaturalRawFlow.work,NaturalRawFlow.solves⟩ : Algorithm NaturalRawFlow.output).first RawSaved).prepare rawInput

def pipelineInput (z : NaturalRawFlow.Output × RawSaved) : ShortcutPipeline.Input × Nat :=
  let a := z.1.1
  ((NaturalRawFlow.n a,NaturalRawFlow.m a,z.1.2.1,z.2.2.1,NaturalRawFlow.ends a,z.1.2.2.1,z.1.2.2.2,z.2.2.2),z.2.1)

def pipelineStage (z : NaturalRawFlow.Output × RawSaved) : ShortcutPipeline.Output × Nat :=
  let x := pipelineInput z
  (ShortcutPipeline.reverseOutput x.1,x.2)

def pipelinePlan : Algorithm pipelineStage :=
  ((⟨ShortcutPipeline.reversePlan.kernel,ShortcutPipeline.work,ShortcutPipeline.reverse_solves⟩ : Algorithm ShortcutPipeline.reverseOutput).first Nat).prepare pipelineInput

def finish (z : Output × Nat) : Output :=
  let r := z.1.2
  (z.1.1,if z.2=1 then r else (2,r.2))

def recordStage (z : ShortcutPipeline.Output × Nat) : Output := finish (ShortcutRecordsWord.output z.1,z.2)
def recordPlan : Algorithm recordStage :=
  ((⟨ShortcutRecordsWord.plan.kernel,ShortcutRecordsWord.work,ShortcutRecordsWord.solves⟩ : Algorithm ShortcutRecordsWord.output).first Nat).map finish

def output (x : Input) : Output := recordStage (pipelineStage (rawStage (scaleStage x)))
def plan : Algorithm output := ((scalePlan.thenDo rawPlan).thenDo pipelinePlan).thenDo recordPlan

def work (x : Input) : Nat :=
  RawScaleWord.work x.1+NaturalRawFlow.work (rawInput (scaleStage x)).1+
  ShortcutPipeline.work (pipelineInput (rawStage (scaleStage x))).1+
  ShortcutRecordsWord.work (pipelineStage (rawStage (scaleStage x))).1+3

-- Sketch: The three frame actions add three units to the
-- explicit costs of the already verified four subregions.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change RawScaleWord.work x.1+(1+NaturalRawFlow.work (rawInput (scaleStage x)).1)+
    (1+ShortcutPipeline.work (pipelineInput (rawStage (scaleStage x))).1)+
    (ShortcutRecordsWord.work (pipelineStage (rawStage (scaleStage x))).1+1)≤_
  unfold work
  omega

noncomputable def scaleTree : InvariantProgram scalePlan.kernel :=
  InvariantProgram.retain RawScaleWord.code RawScaleWord.tree ScaleSaved
noncomputable def rawTree : InvariantProgram rawPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain NaturalRawFlow.code NaturalRawFlow.tree RawSaved)
noncomputable def pipelineTree : InvariantProgram pipelinePlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain ShortcutPipeline.reverseCode ShortcutPipeline.reverseTree Nat)
noncomputable def recordTree : InvariantProgram recordPlan.kernel :=
  .thenDo (InvariantProgram.retain ShortcutRecordsWord.code ShortcutRecordsWord.tree Nat) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo (.thenDo scaleTree rawTree) pipelineTree) recordTree

set_option maxHeartbeats 20000000 in
-- Preserve the compiled raw arithmetic, sparse elimination,
-- and canonical record emission in disjoint retained frames.
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.CMGPrep.MatchingWords
