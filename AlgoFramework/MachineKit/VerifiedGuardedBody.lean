import MachineKit.VerifiedCountdown
import MachineKit.VerifiedMoving

/-! The rollback and actual metric scan surround an independently
compiled state transition. A failed cap check retains the old
state at the measured body's final action. -/
namespace Engine.GuardedCountdown
open MachineKit.Control Formalgo Formalgo.Lib.IR

variable {A : Type} [Layout A] [Formalgo.Code A ℕ] [Loader A]
    [Layout.MetricBound A] [ClonePlan A] [RawMetricPlan.Measure A]

/-- Compose the actual ownership copy, transition, metric scan,
and checked selection. Each independent region retains its
actual source charge. -/
def verifiedBody (f : A → A) (step : VerifiedRegion f)
    (copy : VerifiedRegion (fun x : Frame A => (x.2,x)))
    (measure : VerifiedRegion (fun x : A => (x,RawMetricPlan.measure x)))
    (choose : VerifiedRegion (finish (A:=A))) : VerifiedRegion (next f) :=
  (((copy.thenDo (step.first (Tail A))).thenDo (measure.first (Tail A))).thenDo choose).congr
    (fun x => by unfold finish next trialOK accepted; simp only [RawMetricPlan.metric_eq]; split_ifs <;> rfl)

end Engine.GuardedCountdown
