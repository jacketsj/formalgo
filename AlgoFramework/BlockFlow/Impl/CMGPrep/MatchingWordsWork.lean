import BlockFlow.Impl.CMGPrep.MatchingWords
import Engine.Library.ShortcutWorkLog
import Engine.Library.ShortcutPipelineShape
import MachineKit.MobileGrowth

/-! Physical matching time propagates the checked metric
through the sparse front pipeline. Its canonical output
pass has at most the preallocated handle count, and the
intermediate metric is polynomial in the initial metric
because the preceding compiled regions have fixed depth. -/

namespace BlockFlow.Impl.CMGPrep.MatchingWords

open Engine Engine.RationalWords Engine.Library MachineKit.Control Formalgo.Lib.IR

/-- The source dimensions of every retained stage are
unchanged, even on malformed flow and scale replies. -/
def dim (x : Input) : ShortcutPipeline.Input := (x.2.1.2.2.1,x.2.1.2.2.2.1,0,0,[],[],[],[])
def front (x : Input) := pipelineStage (rawStage (scaleStage x))
def frontPlan : Algorithm front := (scalePlan.thenDo rawPlan).thenDo pipelinePlan

def frontWork (x : Input) := RawScaleWord.work x.1+5*ShortcutPipeline.m (dim x)+ShortcutPipeline.n (dim x)+13+
  ShortcutPipeline.publicWork (dim x)+2

theorem front_solves : frontPlan.kernel.Solves (fun x y => y=front x) frontWork := by
  apply frontPlan.correct.bound
  intro x
  change RawScaleWord.work x.1+(1+NaturalRawFlow.work (rawInput (scaleStage x)).1)+
      (1+ShortcutPipeline.work (pipelineInput (rawStage (scaleStage x))).1)≤_
  rw [ShortcutPipeline.work_public]
  have h : ShortcutPipeline.publicWork (pipelineInput (rawStage (scaleStage x))).1=ShortcutPipeline.publicWork (dim x) := rfl
  rw [h]
  change RawScaleWord.work x.1+(1+(5*ShortcutPipeline.m (dim x)+ShortcutPipeline.n (dim x)+13))+
      (1+ShortcutPipeline.publicWork (dim x))≤_
  unfold frontWork
  omega

instance : Growth frontWork := by
  haveI hs : Growth (fun x : Input => ShortcutPipeline.span (dim x)) := by unfold ShortcutPipeline.span ShortcutPipeline.n ShortcutPipeline.m dim; dsimp only; infer_instance
  haveI h : Growth (fun x : Input => ShortcutPipeline.publicWork (dim x)) := by
    apply Growth.of_le (g := fun x : Input => 10000*ShortcutPipeline.span (dim x)*(ShortcutPipeline.span (dim x)+2)^2)
    intro x
    have hl : ShortcutPipeline.logSpan (dim x)≤ShortcutPipeline.span (dim x)+2 := by
      unfold ShortcutPipeline.logSpan
      exact Nat.add_le_add_right (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) 1
    exact (ShortcutPipeline.publicWork_log _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))
  letI : Growth (fun x : Input => RawScaleWord.work x.1) := Growth.fst RawScaleWord.work
  letI : Growth (fun x : Input => ShortcutPipeline.m (dim x)) := by unfold ShortcutPipeline.m dim; dsimp only; infer_instance
  letI : Growth (fun x : Input => ShortcutPipeline.n (dim x)) := by unfold ShortcutPipeline.n dim; dsimp only; infer_instance
  unfold frontWork
  infer_instance

noncomputable def frontTree : InvariantProgram frontPlan.kernel := .thenDo (.thenDo scaleTree rawTree) pipelineTree

set_option maxHeartbeats 10000000 in
-- Reuse the three already compiled framed stages.
noncomputable def frontCode := compile_invariant_region(frontTree)

-- Sketch: The fixed front controller has a polynomial
-- range envelope. Its output metric therefore has a
-- uniform polynomial bound on the initial input metric.
theorem front_metric : ∃ C d : Nat, ∀ x : Input,
    inputMetric (front x) ≤ C*(inputMetric x+2)^d :=
  (frontCode.metricGrowth front_solves).bound

instance : Growth work := by
  letI : Growth (fun x : ShortcutPipeline.Output × Nat => ShortcutRecordsWord.work x.1) := Growth.fst ShortcutRecordsWord.work
  letI hg : Growth (fun x : Input => ShortcutRecordsWord.work (front x).1) :=
    frontCode.nextGrowth front_solves (fun x : ShortcutPipeline.Output × Nat => ShortcutRecordsWord.work x.1)
  have he : ∀ x : Input, work x = frontWork x+ShortcutRecordsWord.work (front x).1+1 := by
    intro x
    unfold work frontWork front
    rw [ShortcutPipeline.work_public]
    have h : ShortcutPipeline.publicWork (pipelineInput (rawStage (scaleStage x))).1=ShortcutPipeline.publicWork (dim x) := rfl
    rw [h]
    change RawScaleWord.work x.1+(5*ShortcutPipeline.m (dim x)+ShortcutPipeline.n (dim x)+13)+_+_+3 = _
    omega
  letI : Growth (fun x : Input => frontWork x+ShortcutRecordsWord.work (front x).1+1) := Growth.add
  exact Growth.of_le (g := fun x : Input => frontWork x+ShortcutRecordsWord.work (front x).1+1) (fun x => (he x).le)

attribute [charge_atom] work

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGPrep.MatchingWords
