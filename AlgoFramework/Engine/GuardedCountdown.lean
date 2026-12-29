import Engine.MeteredCountdown
import Engine.ClonePlan
import Engine.RawMetricPlan

/-! A generic bounded controller with a checked live-state
cap. The actual next state is measured once before it can
become a subsequent input. Overflow retains the previous
state and sets a terminal flag. No work already executed
is suppressed by the guard. -/
namespace Engine.GuardedCountdown
open MachineKit.Control Formalgo Formalgo.Lib.IR

abbrev Frame (A : Type) := (ℕ × ℕ × ℕ) × A
variable {A : Type} [Code A ℕ] [ClonePlan A] [RawMetricPlan.Measure A]
variable (f : A → A) (step : Algorithm f) (finished : A → ℕ)

def remaining (x : Frame A) := x.1.1
def cap (x : Frame A) := x.1.2.1
def aborted (x : Frame A) := x.1.2.2
def flag (x : Frame A) := if aborted x=0 then finished x.2 else 1

def accepted (x : Frame A) : Prop := inputMetric (f x.2)≤cap x
instance (x : Frame A) : Decidable (accepted f x) := by unfold accepted; infer_instance

def next (x : Frame A) : Frame A :=
  if accepted f x then ((remaining x-1,cap x,aborted x),f x.2)
  else ((remaining x-1,cap x,1),x.2)

abbrev Tail (A : Type) := (ℕ × ℕ × ℕ) × A
abbrev Trial (A : Type) := (A × RawMetricPlan.Stats) × Tail A

/-- The caller keeps one explicitly copied rollback state. -/
def prepare : Algorithm (fun x : Frame A => (x.2,x)) :=
  ((ClonePlan.plan A).second (ℕ × ℕ × ℕ)).map (fun z => (z.2.1,z.1,z.2.2))
def trialPlan : Algorithm (fun x : Frame A => (f x.2,x)) :=
  prepare.thenDo (step.first (Tail A))
def measurePlan : Algorithm (fun x : Frame A => ((f x.2,RawMetricPlan.measure (f x.2)),x)) :=
  trialPlan f step |>.thenDo ((RawMetricPlan.plan A).first (Tail A))

def trialOK (z : Trial A) : Prop := max z.1.2.1 z.1.2.2≤cap z.2
instance (z : Trial A) : Decidable (trialOK z) := by unfold trialOK; infer_instance

def finish (z : Trial A) : Frame A :=
  if trialOK z then ((remaining z.2-1,cap z.2,aborted z.2),z.1.1)
  else ((remaining z.2-1,cap z.2,1),z.2.2)

def body : Algorithm (next f) := (measurePlan f step |>.map finish).congr (fun x => by
  unfold finish next trialOK accepted
  simp only [RawMetricPlan.metric_eq]
  split_ifs <;> rfl)

-- Sketch: The actual checked body always decrements the public
-- rank once, including any execution that runs into overflow.
theorem next_remaining (x : Frame A) : remaining (next f x)=remaining x-1 := by
  unfold next; split_ifs <;> rfl

def workStep (x : Frame A) := ClonePlan.work x.2+step.cost x.2+
  RawMetricPlan.work (f x.2)+2

theorem body_cost (x : Frame A) : (body f step).cost x≤workStep f step x := by
  change ClonePlan.work x.2+1+step.cost x.2+RawMetricPlan.work (f x.2)+1≤_
  unfold workStep
  omega

def kernel := Countdown.controller remaining (flag finished) (next f) (workStep f step)
def output := Countdown.output remaining (flag finished) (next f)
def work := Countdown.metered remaining (flag finished) (next f) (workStep f step)

theorem solves : (kernel f step finished).Solves (fun x y=>y=output f finished x) (work f step finished) :=
  Countdown.solves_metered _ _ _ _ (fun x _ => next_remaining f x)

end Engine.GuardedCountdown
