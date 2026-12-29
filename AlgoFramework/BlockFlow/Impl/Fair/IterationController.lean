import BlockFlow.Impl.Fair.StepLive
import Engine.MeteredCountdown

/-! # Meter the actual residual loop on the word machine

The outer wrapper retains the remaining fuel and terminal flag.
It debits the price of each actual step plus the cost of moving
the two scalar fields. No monotonicity of cut sizes is required.
-/

namespace BlockFlow.Impl.Fair.IterationWords
open Engine MachineKit.Control

abbrev State := StepWords.Input × Nat × Nat

def fuel (x : State) := x.2.1
def flag (x : State) := x.2.2

def finish (y : StepWords.Output × Nat × Nat) : State := (y.1.2,y.2.1-1,1-y.1.1)
def step (x : State) := finish (StepWords.output x.1,x.2)
def price (x : State) := StepWords.work x.1 + 1

def stepPlan : Algorithm step := (StepWords.program.first (Nat × Nat)).map finish

def run := Countdown.run flag step
def output := Countdown.output fuel flag step
def controller := Countdown.controller fuel flag step price
def work := Countdown.metered fuel flag step price

theorem solves : controller.Solves (fun x y => y = output x) work :=
  Countdown.solves_metered fuel flag step price (fun _ _ => rfl)

theorem step_live {M : Nat} {x : State} (hm : 1 < M) (h : SizeOK M x) :
    SizeOK (M+1) (step x) := by
  obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp h
  have hv := (SizeOK.pair_iff.mp (StepWords.live hm ha)).2
  have hf := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hb).1
  unfold step finish
  exact SizeOK.pair_iff.mpr ⟨hv,SizeOK.pair_iff.mpr
    ⟨SizeOK.nat_iff.mpr ((Nat.sub_le _ 1).trans_lt (Nat.lt_succ_of_lt hf)),SizeOK.nat_iff.mpr (by dsimp only; omega)⟩⟩

def bound : IterationBound (Kernel.call step price) where
  cap := .linear 1
  inv m i x := 1 < m → SizeOK (m+i) x
  start := by intro m x hx _; exact hx
  step := by
    intro m k x y j hx hr hm
    rw [hr.1]
    exact step_live (by omega : 1 < m+k) (hx hm)
  fits := by
    intro m k x hm h
    simpa only [Envelope.linear,Nat.one_mul] using h hm

instance : Growth price := by
  letI := Growth.fst (B := Nat × Nat) StepWords.work
  unfold price
  infer_instance

set_option synthInstance.maxSize 65536 in
-- Use the invariant to cover every visited state in the metric bound.
instance : Growth work := by
  letI : Growth fuel := by unfold fuel; infer_instance
  exact Countdown.metered_growth fuel flag step price bound

end BlockFlow.Impl.Fair.IterationWords
