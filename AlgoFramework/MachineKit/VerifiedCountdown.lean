import MachineKit.VerifiedRegion
import MachineKit.GuardedCountdownRegion
import MachineKit.MobileLoop

/-! A typed compiled countdown whose body is an independently
verified region. Pricing uses that region's actual charge, and
the invariant is carried across its abstract call boundary. -/
namespace MachineKit.Control
open Engine Formalgo Formalgo.Lib.IR

variable {A : Type} [Layout A] [Formalgo.Code A ℕ]
    [Loader A] [Layout.MetricBound A]

/-- No quotation of the supplied body is needed. Its exact
source work determines both the metered controller and the
polynomial machine-size certificate. -/
def VerifiedRegion.countdown (rem flag : A → ℕ) [Growth rem]
    (f : A → A) (b : VerifiedRegion f)
    (test : CheckedProbe (Countdown.more rem flag))
    (hb : ∀ x, Countdown.more rem flag x → rem (f x)=rem x-1)
    (inv : IterationBound (Kernel.call f b.plan.cost)) :
    VerifiedRegion (Countdown.output rem flag f) := by
  letI := b.growth
  let lim := max test.limit b.limit
  let work := Countdown.metered rem flag f b.plan.cost
  have hw : Growth work := Countdown.metered_growth _ _ _ _ inv
  exact ⟨⟨Countdown.controller rem flag f b.plan.cost,work,
      Countdown.solves_metered _ _ _ _ hb⟩,hw,lim,
    Mobile.loopBound (test.code.raiseLimit (le_max_left _ _))
      ((b.code.expandSource (Countdown.expand b.plan (fun _=>le_rfl))).raiseLimit (le_max_right _ _)) inv⟩

end MachineKit.Control

namespace Engine.GuardedCountdown
open MachineKit.Control Formalgo Formalgo.Lib.IR
variable {A : Type} [Layout A] [Formalgo.Code A ℕ] [Loader A]
    [Layout.MetricBound A] [ClonePlan A] [RawMetricPlan.Measure A]

/-- The live-state invariant depends on the checked transition,
so it is valid for any independently realized body price. -/
def liveBoundFor (f : A → A) (price : Frame A → ℕ) :
    IterationBound (Kernel.call (next f) price) :=
  let old := liveBound f (Algorithm.act f)
  { cap := old.cap
    inv := old.inv
    start := old.start
    step := by
      intro m k x y j hx hy
      obtain ⟨rfl,_⟩ := hy
      exact old.step hx (Kernel.call_run _ _ x)
    fits := old.fits }

instance : Growth (remaining (A:=A)) := by unfold remaining; infer_instance

/-- An actual rollback/measure/accept body may be assembled
from independent regions. Its source invariant and metered
ranked controller then compile directly. -/
def verified (f : A → A) (flagA : A → ℕ) (b : VerifiedRegion (next f))
    (test : CheckedProbe (Countdown.more remaining (flag flagA))) :
    VerifiedRegion (output f flagA) :=
  VerifiedRegion.countdown remaining (flag flagA) (next f) b test
    (fun x _=>next_remaining f x) (liveBoundFor f b.plan.cost)

end Engine.GuardedCountdown
