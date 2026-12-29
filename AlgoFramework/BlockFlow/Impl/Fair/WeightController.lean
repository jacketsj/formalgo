import BlockFlow.Impl.Fair.WeightInvariant
import BlockFlow.Impl.Fair.WeightGrowth
import Engine.Countdown

/-!
# The early-return weight loop

A terminal cut stops the loop immediately. Live state uses a fixed
multiple of the entry cap on every step, including malformed entries.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine MachineKit.Control

def remaining (x : State) := x.1.1
def flag (x : State) := x.1.2.2.1.1
def price (x : State) := fee x.1.2.1
def run := Countdown.run flag step
def output := Countdown.output remaining flag step
def controller := Countdown.controller remaining flag step price
def work := Countdown.work remaining price

theorem loop_solves : controller.Solves (fun x y => y = output x) work :=
  Countdown.solves remaining flag step price (fun _ _ => rfl) (fun _ _ => le_rfl)

def plan : Algorithm output := ⟨controller,work,loop_solves⟩

def extent : Envelope where
  eval m _ := liveCap m
  mono := by intro m n i j h _; unfold liveCap; omega
  covers := by intro m i; unfold liveCap; omega
  small := by
    intro A _ f g hf _
    letI := hf
    unfold liveCap
    infer_instance

set_option synthInstance.maxSize 8192 in
-- The control state includes both incidence layouts and the running sum.
def bound : IterationBound (Kernel.call step price) where
  cap := extent
  inv m _ := live m
  start := by
    intro m x h
    have hc := (SizeOK.pair_iff.mp h).1
    exact ⟨(SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hc).2).1,
      h.widen (by unfold liveCap; omega)⟩
  step := by
    intro m k x y j h hr
    rw [hr.1]
    exact live_step x h
  fits _ h := h.2

attribute [charge_atom] work
instance : Growth work := by
  haveI : Growth price := state_growth
  unfold work Countdown.work remaining
  infer_instance

end BlockFlow.Impl.Fair.WeightLoop
