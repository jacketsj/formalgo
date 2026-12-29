import BlockFlow.Impl.Finite.StageWords.Controller.PointGuard
import Engine.ClonePlan

/-! Physical continuation after a bounded numerical retry.
The persistent state is updated only after the accepted
readout and the actual output-width scan. Both outcomes
retain the entire pre-drawn segment's consumed offset. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage MachineKit.Control

abbrev SolvedFrame := RetryFrame × (Engine.FixedGrid.Storage.Dynamic × ℕ)
def nextState (x : SolvedFrame) : State :=
  let old := x.1.1.1.1.2
  atIndex old (old.2.2+tapeSize x.1.1)
def rejectSolve (x : SolvedFrame) := failed (nextState x)
abbrev ReadoutTail := State × ℕ × ℕ

def readoutTail (x : SolvedFrame) : ReadoutTail :=
  (nextState x,pointBits (a x.1.1.1.1) (ell x.1.1.1.1) (g x.1.1.1.1),C x.1.1.1.1)
def readoutPrepare : Algorithm (fun x : SolvedFrame => (readoutInput x.1 x.2.1,readoutTail x)) :=
  (ClonePlan.plan SolvedFrame).map (fun z => (readoutInput z.1.1 z.1.2.1,readoutTail z.2))
def observedReadout : Algorithm (fun x : SolvedFrame => (Readout.output (readoutInput x.1 x.2.1),readoutTail x)) :=
  readoutPrepare.thenDo (Readout.plan.first ReadoutTail)

abbrev OutputFrame := PointWords × ReadoutTail
abbrev GuardFrame := ℕ × OutputFrame

def outputPower : Algorithm (fun z : OutputFrame => (Library.cappedPower z.2.2.1 z.2.2.2,z)) :=
  (Library.cappedPowerPlan.first OutputFrame).prepare (fun z : OutputFrame => ((z.2.2.1,z.2.2.2),z))
def guardInput (z : GuardFrame) : PointGuard.Input × State := ((z.2.1,z.1),z.2.2.1)
abbrev GuardResult := (PointGuard.Input × ℕ) × State

def acceptedGuard : Algorithm (fun z : OutputFrame =>
    (((z.1,Library.cappedPower z.2.2.1 z.2.2.2),PointGuard.test (z.1,Library.cappedPower z.2.2.1 z.2.2.2)),z.2.1)) :=
  (outputPower.map guardInput).thenDo (PointGuard.plan.first State)

def completeGuard (z : GuardResult) : Refined :=
  if z.1.2=1 then (withPoint z.2 z.1.1.1,1) else failed z.2

def acceptedPlan : Algorithm (fun x : SolvedFrame =>
    let p := Readout.output (readoutInput x.1 x.2.1)
    if pointFlag p (pointCap x.1.1.1.1) then (withPoint (nextState x) p,1) else failed (nextState x)) :=
  ((observedReadout.thenDo acceptedGuard).map completeGuard).congr (fun x => by
    unfold completeGuard PointGuard.test readoutTail nextState pointCap power
    dsimp only
    split_ifs <;> simp_all)

/-- The rejection path discards the transient retry state;
there is no hidden solver work on a failed trial result. -/
def afterRetryPlan : Algorithm (fun x : SolvedFrame => afterRetry x.1 x.2) :=
  (Algorithm.branch (fun x : SolvedFrame => x.2.2=1) acceptedPlan (Algorithm.act rejectSolve)).congr
    (fun x => by unfold afterRetry rejectSolve nextState; split_ifs <;> rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
