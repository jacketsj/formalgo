import BlockFlow.Impl.Fair.CorrectionWords.Live
import Engine.MeteredCountdown

/-! # Meter bounded contractions and stop on the first cut

The price follows the visited states. No step changes the bound
on the packed fields, even for arbitrary untrusted solver outputs.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords.Loop
open Engine MachineKit.Control

abbrev State := CorrectionWords.Input × Nat × Nat

def fuel (x : State) := x.2.1
def flag (x : State) := x.2.2

def finish (y : CorrectionWords.Output × Nat × Nat) : State := (y.1.2,y.2.1-1,1-y.1.1)
def step (x : State) := finish (CorrectionWords.output x.1,x.2)
def price (x : State) := CorrectionWords.work x.1 + 1

def stepPlan : Algorithm step := (CorrectionWords.program.first (Nat × Nat)).map finish

def run := Countdown.run flag step
def output := Countdown.output fuel flag step
def controller := Countdown.controller fuel flag step price
def work := Countdown.metered fuel flag step price

theorem solves : controller.Solves (fun x y => y = output x) work :=
  Countdown.solves_metered fuel flag step price (fun _ _ => rfl)

theorem step_live {M : Nat} {x : State} (hm : 1 < M) (h : SizeOK M x) :
    SizeOK M (step x) := by
  obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp h
  have hv := (SizeOK.pair_iff.mp (CorrectionWords.live _ hm ha)).2
  have hf := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hb).1
  unfold step finish
  exact SizeOK.pair_iff.mpr ⟨hv,SizeOK.pair_iff.mpr
    ⟨SizeOK.nat_iff.mpr ((Nat.sub_le _ 1).trans_lt hf),SizeOK.nat_iff.mpr (by dsimp only; omega)⟩⟩

def bound : IterationBound (Kernel.call step price) where
  cap := .linear 0
  inv m _ x := 1 < m → SizeOK m x
  start := by intro m x hx _; exact hx
  step := by
    intro m k x y j hx hr hm
    rw [hr.1]
    exact step_live hm (hx hm)
  fits := by
    intro m k x hm h
    simpa only [Envelope.linear,Nat.zero_mul,Nat.add_zero] using h hm

instance : Growth price := by
  letI := Growth.fst (B := Nat × Nat) CorrectionWords.work
  unfold price
  infer_instance

set_option synthInstance.maxSize 65536 in
-- Use the invariant to cover every visited state in the metric bound.
instance : Growth work := by
  letI : Growth fuel := by unfold fuel; infer_instance
  exact Countdown.metered_growth fuel flag step price bound

attribute [charge_atom] work

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

noncomputable def stepTree : InvariantProgram stepPlan.kernel :=
  .thenDo (.retain CorrectionWords.code CorrectionWords.tree (Nat × Nat)) (.infer (Kernel.act finish))

noncomputable def tree : InvariantProgram controller :=
  .loop (Countdown.more fuel flag) bound
    (.expand (Countdown.expand stepPlan (cost := price) (fun _ => le_rfl)) stepTree)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.CorrectionWords.Loop
